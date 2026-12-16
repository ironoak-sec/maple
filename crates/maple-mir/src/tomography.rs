//! Security Computed Tomography — Multi-Angle Inverse-Radon Factor Graph for
//! Zero-List Black-Box API & Protocol Reconstruction.
//!
//! Borrowed from Medical Radiology (Computed Tomography / Inverse Radon Transform)
//! and Economics (Samuelson's Revealed Preference Theory): rather than hardcoding
//! third-party library/framework catalogs, this pass reconstructs the hidden
//! protocol role of unresolved external symbols and handles strictly from
//! observable boundary projections across the workspace's lowered MIR:
//!
//! 1. **Return-Value Revealed Preference (Back-Projection):** How callers consume
//!    `r = F(x)` (RFC-9110 HTTP response reads like `r.status_code`/`r.headers`/
//!    `r.json()`/`r.text`/`r.data -> res.json(...)`, or HTTP response mutations
//!    like `r.set_cookie(...)`/`r.headers[...] = ...`).
//! 2. **IANA URI-Scheme Constructor Projection:** Transitive handle tagging from
//!    `ldap://`, `ldaps://`, `postgres://`, `mysql://`, `sqlite://`, `mongodb://`,
//!    `jdbc:` URI literals through factory/connection constructors (up to 3 hops).
//! 3. **Cross-Call-Site Argument Grammar Tomography (Radon Sharing):** Bayesian
//!    evidence aggregation over constant/template arguments passed to `(Symbol, slot)`
//!    across all files in the workspace, with negative counter-evidence gating.
//! 4. **Transport & Protocol Keyword/Option Projection:** RFC-9110 / transport
//!    option keys (`timeout`, `verify`, `allow_redirects`, `proxies`, `mimetype`,
//!    `content_type`) revealing client vs response roles.

use std::collections::{HashMap, HashSet};

use maple_lower::boundary;

use crate::ir::{Callee, FnId, LocalId, MirFn, MirInstKind, MirModule, Operand, Place, Rvalue};
use crate::summary::infer_embedded_grammar;

/// Reconstructed hidden protocol role of an unresolved external symbol or handle.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum InferredProtocol {
    /// Outbound HTTP/network client (`arg` is RFC-3986 URI -> SSRF; return is external network data).
    HttpClient,
    /// HTTP response constructor/builder (`arg` is HTML response body unless non-HTML MIME is set).
    HttpResponse,
    /// Directory / LDAP channel (RFC-4515 / RFC-4516).
    LdapChannel,
    /// SQL database execution boundary.
    SqlDbChannel,
    /// XPath evaluation boundary.
    XPathBoundary,
}

/// Canonical language-scoped key for an unresolved external symbol across files.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymbolKey {
    pub lang: &'static str,
    pub stem: String,
    pub method: String,
}

/// Local handle key inside a single function `(file_id, fn_id, local_id)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct HandleKey {
    pub file_id: u32,
    pub fn_id: FnId,
    pub local: LocalId,
}

/// Per-callsite key `(file_id, fn_id, call_span)`.
pub type CallSiteKey = (u32, FnId, (u32, u32));

/// Workspace-wide reconstructed protocol roles produced before MIR execution.
#[derive(Clone, Debug, Default)]
pub struct WorkspaceTomography {
    /// Cross-file Radon-inverted `(SymbolKey, arg_slot) -> InferredProtocol`.
    pub symbol_slots: HashMap<(SymbolKey, usize), InferredProtocol>,
    /// Per-callsite revealed-preference roles `CallSiteKey -> (InferredProtocol, slot)`.
    pub call_roles: HashMap<CallSiteKey, (InferredProtocol, usize)>,
    /// Per-local handle protocol channels from IANA URI-scheme constructor projection.
    pub handle_channels: HashMap<HandleKey, InferredProtocol>,
    /// Telemetry: number of distinct external symbol slots reconstructed.
    pub reconstructed_symbols: usize,
}

impl WorkspaceTomography {
    /// Looks up a reconstructed protocol role for an unresolved call site, checking
    /// per-callsite revealed preference first, then workspace-wide symbol tomography.
    pub fn lookup_call(
        &self,
        module: &MirModule,
        func: &MirFn,
        callee: &Callee,
        recv_expr_lower: Option<&str>,
        method_leaf: &str,
        span: (u32, u32),
    ) -> Option<(InferredProtocol, usize)> {
        if let Some(&hit) = self.call_roles.get(&(module.file_id, func.id, span)) {
            return Some(hit);
        }
        if let Callee::Method { receiver, .. } = callee
            && let Some(loc) = operand_root_local(receiver)
            && let Some(&ch) = self.handle_channels.get(&HandleKey {
                file_id: module.file_id,
                fn_id: func.id,
                local: loc,
            })
        {
            return Some((ch, usize::MAX));
        }
        let import_map = build_import_alias_map(module);
        let sym = canonical_symbol_key(
            module,
            func,
            callee,
            recv_expr_lower,
            method_leaf,
            &import_map,
        )?;
        for slot in 0..4 {
            if let Some(&proto) = self.symbol_slots.get(&(sym.clone(), slot)) {
                return Some((proto, slot));
            }
        }
        None
    }
}

#[derive(Default, Clone, Debug)]
struct SlotEvidence {
    http_client: u32,
    http_response: u32,
    ldap: u32,
    sql: u32,
    xpath: u32,
    counter: u32,
}

impl SlotEvidence {
    fn resolve(&self) -> Option<InferredProtocol> {
        let scores = [
            (InferredProtocol::HttpClient, self.http_client),
            (InferredProtocol::HttpResponse, self.http_response),
            (InferredProtocol::LdapChannel, self.ldap),
            (InferredProtocol::SqlDbChannel, self.sql),
            (InferredProtocol::XPathBoundary, self.xpath),
        ];
        let mut best = (InferredProtocol::HttpClient, 0u32);
        let mut second = 0u32;
        for (p, s) in scores {
            if s > best.1 {
                second = best.1;
                best = (p, s);
            } else if s > second {
                second = s;
            }
        }
        if best.1 < 2 || best.1 < second.saturating_mul(2) {
            return None;
        }
        let counter_ok = match best.0 {
            InferredProtocol::HttpClient | InferredProtocol::HttpResponse => best.1 >= self.counter,
            InferredProtocol::LdapChannel
            | InferredProtocol::SqlDbChannel
            | InferredProtocol::XPathBoundary => best.1 >= self.counter.saturating_mul(2),
        };
        counter_ok.then_some(best.0)
    }
}

#[derive(Default, Clone, Debug)]
struct ReturnUsage {
    strong_http_resp_read: bool,
    weak_http_body_read: bool,
    body_forwarded_to_resp: bool,
    http_resp_mutated: bool,
    non_html_mime_set: bool,
}

/// Runs Security Computed Tomography across all lowered `MirModule`s in a workspace.
pub fn reconstruct_workspace_tomography(modules: &[MirModule]) -> WorkspaceTomography {
    let mut topo = WorkspaceTomography::default();
    if modules.is_empty() {
        return topo;
    }

    // Collect workspace-defined function names so internal helpers are never treated as black-box APIs.
    let mut defined_fns: HashSet<(&'static str, String)> = HashSet::new();
    for m in modules {
        for f in &m.functions {
            if f.name != "<module>" {
                defined_fns.insert((m.language, f.name.to_ascii_lowercase()));
            }
        }
    }

    let mut evidence: HashMap<(SymbolKey, usize), SlotEvidence> = HashMap::new();

    for m in modules {
        let import_map = build_import_alias_map(m);
        for f in &m.functions {
            if f.blocks.is_empty() || f.is_test {
                continue;
            }
            project_function(m, f, &import_map, &defined_fns, &mut evidence, &mut topo);
        }
    }

    for (key, ev) in evidence {
        if let Some(proto) = ev.resolve() {
            topo.symbol_slots.insert(key, proto);
        }
    }
    topo.reconstructed_symbols = topo.symbol_slots.len();
    topo
}

fn project_function(
    module: &MirModule,
    func: &MirFn,
    import_map: &HashMap<String, String>,
    defined_fns: &HashSet<(&'static str, String)>,
    evidence: &mut HashMap<(SymbolKey, usize), SlotEvidence>,
    topo: &mut WorkspaceTomography,
) {
    // 1. Collect local string literals, `require("mod")` bindings, option-map keys, and aliases.
    let mut str_consts: HashMap<LocalId, String> = HashMap::new();
    let mut str_templates: HashMap<LocalId, String> = HashMap::new();
    let mut req_mods: HashMap<LocalId, String> = HashMap::new();
    let mut map_keys: HashMap<LocalId, Vec<String>> = HashMap::new();
    let mut alias_parent: HashMap<LocalId, LocalId> = HashMap::new();
    let mut local_containers: HashSet<LocalId> = HashSet::new();
    let mut handle_proto: HashMap<LocalId, InferredProtocol> = HashMap::new();

    let resp_param_locals: HashSet<LocalId> = func
        .locals
        .iter()
        .filter(|l| {
            l.is_param
                && boundary::is_response_param(module.language, &l.name, l.type_name.as_deref())
        })
        .map(|l| l.id)
        .collect();

    for bb in &func.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign { dest, rvalue } => match rvalue {
                    Rvalue::Use(Operand::ConstStr(s)) => {
                        if let Some(p) = classify_uri_scheme_literal(s) {
                            handle_proto.insert(*dest, p);
                        }
                        str_consts.insert(*dest, s.clone());
                    }
                    Rvalue::Use(Operand::Copy(Place::Local(src)))
                    | Rvalue::Cast {
                        operand: Operand::Copy(Place::Local(src)),
                        ..
                    } => {
                        alias_parent.insert(*dest, *src);
                        if let Some(s) = str_consts.get(src).cloned() {
                            str_consts.insert(*dest, s);
                        }
                        if let Some(t) = str_templates.get(src).cloned() {
                            str_templates.insert(*dest, t);
                        }
                        if let Some(&p) = handle_proto.get(src) {
                            handle_proto.insert(*dest, p);
                        }
                    }
                    Rvalue::StringConcat(ops) => {
                        let skel = build_concat_skeleton(ops, &str_consts);
                        if !skel.is_empty() {
                            str_templates.insert(*dest, skel);
                        }
                    }
                    Rvalue::Format { fmt, .. } => {
                        if let Some(s) = resolve_str_op(fmt, &str_consts) {
                            str_templates.insert(*dest, s);
                        }
                    }
                    Rvalue::MapLit(entries) => {
                        local_containers.insert(*dest);
                        let keys: Vec<String> = entries
                            .iter()
                            .filter_map(|(k, _)| {
                                k.as_ref()
                                    .and_then(|op| resolve_str_op(op, &str_consts))
                                    .map(|s| s.to_ascii_lowercase())
                            })
                            .collect();
                        if !keys.is_empty() {
                            map_keys.insert(*dest, keys);
                        }
                    }
                    Rvalue::ArrayLit(_) => {
                        local_containers.insert(*dest);
                    }
                    _ => {}
                },
                MirInstKind::Store {
                    place: Place::Local(dest),
                    value,
                } => match value {
                    Operand::ConstStr(s) => {
                        if let Some(p) = classify_uri_scheme_literal(s) {
                            handle_proto.insert(*dest, p);
                        }
                        str_consts.insert(*dest, s.clone());
                    }
                    Operand::Copy(Place::Local(src)) => {
                        alias_parent.insert(*dest, *src);
                        if let Some(s) = str_consts.get(src).cloned() {
                            str_consts.insert(*dest, s);
                        }
                        if let Some(t) = str_templates.get(src).cloned() {
                            str_templates.insert(*dest, t);
                        }
                        if let Some(m) = req_mods.get(src).cloned() {
                            req_mods.insert(*dest, m);
                        }
                        if let Some(&p) = handle_proto.get(src) {
                            handle_proto.insert(*dest, p);
                        }
                        if local_containers.contains(src) {
                            local_containers.insert(*dest);
                        }
                    }
                    _ => {}
                },
                MirInstKind::Call {
                    dest: Some(d),
                    callee,
                    args,
                    ..
                } => {
                    if let Callee::Direct(name) = callee
                        && matches!(name.as_str(), "require" | "__import__")
                        && let Some(mod_name) =
                            args.first().and_then(|a| resolve_str_op(a, &str_consts))
                    {
                        req_mods.insert(*d, normalize_module_stem(&mod_name));
                    }
                    if let Callee::Direct(name) = callee
                        && name == "await"
                        && let Some(src) = args.first().and_then(operand_root_local)
                    {
                        alias_parent.insert(*d, src);
                    }
                    for a in args {
                        if let Some(s) = resolve_str_op(a, &str_consts)
                            && let Some(p) = classify_uri_scheme_literal(&s)
                        {
                            handle_proto.insert(*d, p);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 2. Transitive IANA URI-Scheme Constructor Projection (up to 3 hops: `Server("ldap://...") -> Connection(srv)`).
    for _ in 0..3 {
        let mut changed = false;
        for bb in &func.blocks {
            for inst in &bb.insts {
                match &inst.kind {
                    MirInstKind::Assign {
                        dest,
                        rvalue:
                            Rvalue::Use(Operand::Copy(Place::Local(src)))
                            | Rvalue::Cast {
                                operand: Operand::Copy(Place::Local(src)),
                                ..
                            },
                    } => {
                        if let Some(&p) = handle_proto.get(src)
                            && handle_proto.insert(*dest, p).is_none()
                        {
                            changed = true;
                        }
                    }
                    MirInstKind::Store {
                        place: Place::Local(dest),
                        value: Operand::Copy(Place::Local(src)),
                    } => {
                        if let Some(&p) = handle_proto.get(src)
                            && handle_proto.insert(*dest, p).is_none()
                        {
                            changed = true;
                        }
                    }
                    MirInstKind::Call {
                        dest: Some(d),
                        args,
                        ..
                    } => {
                        if !handle_proto.contains_key(d)
                            && let Some(p) = args.iter().find_map(|a| {
                                operand_root_local(a).and_then(|id| handle_proto.get(&id).copied())
                            })
                        {
                            handle_proto.insert(*d, p);
                            changed = true;
                        }
                    }
                    _ => {}
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (&loc, &proto) in &handle_proto {
        if matches!(
            proto,
            InferredProtocol::LdapChannel | InferredProtocol::SqlDbChannel
        ) {
            topo.handle_channels.insert(
                HandleKey {
                    file_id: module.file_id,
                    fn_id: func.id,
                    local: loc,
                },
                proto,
            );
        }
    }

    // 3. Collect Samuelson Return-Value Revealed Preference usages for every local.
    let mut usage: HashMap<LocalId, ReturnUsage> = HashMap::new();
    let mut field_derived_from: HashMap<LocalId, (LocalId, String)> = HashMap::new();
    let resolve_root = |mut id: LocalId| -> LocalId {
        for _ in 0..6 {
            if let Some(&p) = alias_parent.get(&id) {
                id = p;
            } else {
                break;
            }
        }
        id
    };

    for bb in &func.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(Operand::Copy(Place::Field { base, field })),
                } => {
                    if let Some(root) = base.root_local().map(&resolve_root) {
                        let f_low = field.to_ascii_lowercase();
                        record_field_read(usage.entry(root).or_default(), &f_low);
                        field_derived_from.insert(*dest, (root, f_low));
                    }
                }
                MirInstKind::Store { place, value } => {
                    if let Some(root) = place.root_local().map(&resolve_root) {
                        let u = usage.entry(root).or_default();
                        if place_has_field_matching(place, |f| {
                            matches!(
                                f,
                                "headers" | "mimetype" | "content_type" | "status_code" | "status"
                            )
                        }) {
                            u.http_resp_mutated = true;
                            if let Some(vs) = resolve_str_op(value, &str_consts)
                                && is_non_html_mime(&vs)
                            {
                                u.non_html_mime_set = true;
                            }
                        }
                    }
                }
                MirInstKind::Call { callee, args, .. } => {
                    if let Callee::Method { receiver, method } = callee {
                        let m_low = method.to_ascii_lowercase();
                        if let Some(root) = operand_root_local(receiver).map(&resolve_root) {
                            let u = usage.entry(root).or_default();
                            record_method_on_return(u, &m_low, args, &str_consts);
                        }
                        // Check `res.json(r.data)` / `res.send(r.body)` where receiver is an HTTP response param!
                        let is_resp_recv = operand_root_local(receiver)
                            .is_some_and(|id| resp_param_locals.contains(&resolve_root(id)));
                        if is_resp_recv
                            && matches!(
                                m_low.as_str(),
                                "json" | "send" | "write" | "end" | "html" | "text" | "body"
                            )
                        {
                            for a in args {
                                if let Operand::Copy(Place::Field { base, field }) = a
                                    && let Some(r_root) = base.root_local().map(&resolve_root)
                                    && is_http_body_field(&field.to_ascii_lowercase())
                                {
                                    usage.entry(r_root).or_default().body_forwarded_to_resp = true;
                                } else if let Some(aloc) = operand_root_local(a)
                                    && let Some((r_root, f_low)) = field_derived_from.get(&aloc)
                                    && is_http_body_field(f_low)
                                {
                                    usage.entry(*r_root).or_default().body_forwarded_to_resp = true;
                                }
                            }
                        }
                    }
                    // Also capture nested field reads passed directly as args (e.g., `print(r.status_code)`).
                    for a in args {
                        if let Operand::Copy(Place::Field { base, field }) = a
                            && let Some(root) = base.root_local().map(&resolve_root)
                        {
                            record_field_read(
                                usage.entry(root).or_default(),
                                &field.to_ascii_lowercase(),
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // 4. Project every unresolved external call into per-callsite roles & workspace Factor Graph!
    for bb in &func.blocks {
        for inst in &bb.insts {
            let MirInstKind::Call {
                dest,
                callee,
                args,
                arg_names,
                is_new,
            } = &inst.kind
            else {
                continue;
            };
            if *is_new || args.is_empty() {
                continue;
            }
            // Skip workspace-defined functions and local container receivers.
            if let Callee::Method { receiver, .. } = callee
                && operand_root_local(receiver).is_some_and(|id| {
                    local_containers.contains(&resolve_root(id))
                        || resp_param_locals.contains(&resolve_root(id))
                })
            {
                continue;
            }
            let (recv_hint, leaf) = extract_callee_names(module, func, callee, &req_mods);
            let leaf_low = leaf.to_ascii_lowercase();
            if defined_fns.contains(&(module.language, leaf_low.clone())) {
                continue;
            }
            let sym = canonical_symbol_key(
                module,
                func,
                callee,
                recv_hint.as_deref(),
                &leaf,
                import_map,
            );
            let Some(sym) = sym else {
                continue;
            };

            // 4a. Check Transport / Response Keyword & Option-Map Projection (P4).
            let kw_proto = classify_kwarg_protocol(arg_names, args, &str_consts, &map_keys);
            if let Some(p) = kw_proto {
                topo.call_roles
                    .insert((module.file_id, func.id, inst.span), (p, 0));
                add_vote(evidence.entry((sym.clone(), 0)).or_default(), p, 3);
            }

            // 4b. Check Return-Value Revealed Preference (P1).
            if let Some(d) = dest {
                let d_root = resolve_root(*d);
                if let Some(u) = usage.get(&d_root) {
                    let is_http_verb = is_client_request_verb(&leaf_low);
                    if u.strong_http_resp_read
                        || (is_http_verb && (u.weak_http_body_read || u.body_forwarded_to_resp))
                    {
                        topo.call_roles.insert(
                            (module.file_id, func.id, inst.span),
                            (InferredProtocol::HttpClient, 0),
                        );
                        add_vote(
                            evidence.entry((sym.clone(), 0)).or_default(),
                            InferredProtocol::HttpClient,
                            3,
                        );
                    } else if u.http_resp_mutated && !u.non_html_mime_set {
                        topo.call_roles.insert(
                            (module.file_id, func.id, inst.span),
                            (InferredProtocol::HttpResponse, 0),
                        );
                        add_vote(
                            evidence.entry((sym.clone(), 0)).or_default(),
                            InferredProtocol::HttpResponse,
                            3,
                        );
                    }
                }
            }

            // 4c. Cross-Call-Site Argument Grammar Tomography (P3).
            for (slot, a) in args.iter().enumerate().take(4) {
                let lit = resolve_str_op(a, &str_consts).or_else(|| {
                    operand_root_local(a).and_then(|id| str_templates.get(&id).cloned())
                });
                let Some(text) = lit else { continue };
                let ev = evidence.entry((sym.clone(), slot)).or_default();
                if let Some(p) = classify_arg_grammar_vote(&text) {
                    add_vote(ev, p, 2);
                } else if !text.trim().is_empty() {
                    ev.counter = ev.counter.saturating_add(1);
                }
            }
        }
    }
}

fn add_vote(ev: &mut SlotEvidence, proto: InferredProtocol, weight: u32) {
    match proto {
        InferredProtocol::HttpClient => ev.http_client = ev.http_client.saturating_add(weight),
        InferredProtocol::HttpResponse => {
            ev.http_response = ev.http_response.saturating_add(weight)
        }
        InferredProtocol::LdapChannel => ev.ldap = ev.ldap.saturating_add(weight),
        InferredProtocol::SqlDbChannel => ev.sql = ev.sql.saturating_add(weight),
        InferredProtocol::XPathBoundary => ev.xpath = ev.xpath.saturating_add(weight),
    }
}

fn classify_uri_scheme_literal(s: &str) -> Option<InferredProtocol> {
    let low = s.trim().to_ascii_lowercase();
    if low.starts_with("ldap://") || low.starts_with("ldaps://") {
        Some(InferredProtocol::LdapChannel)
    } else if low.starts_with("postgres://")
        || low.starts_with("postgresql://")
        || low.starts_with("mysql://")
        || low.starts_with("sqlite://")
        || low.starts_with("mongodb://")
        || low.starts_with("mongodb+srv://")
        || low.starts_with("jdbc:")
    {
        Some(InferredProtocol::SqlDbChannel)
    } else {
        None
    }
}

fn classify_arg_grammar_vote(text: &str) -> Option<InferredProtocol> {
    let trimmed = text.trim();
    let low = trimmed.to_ascii_lowercase();
    if (low.starts_with("http://") || low.starts_with("https://")) && !low.contains('<') {
        return Some(InferredProtocol::HttpClient);
    }
    let skel = if trimmed.contains("__HOLE__") {
        trimmed.to_string()
    } else {
        format!("{trimmed}__HOLE__")
    };
    match infer_embedded_grammar(trimmed, "", &skel) {
        Some((1, _)) => Some(InferredProtocol::SqlDbChannel),
        Some((5, _)) => Some(InferredProtocol::HttpClient),
        Some((8, _)) => Some(InferredProtocol::LdapChannel),
        Some((9, _)) => Some(InferredProtocol::XPathBoundary),
        _ => None,
    }
}

fn classify_kwarg_protocol(
    arg_names: &[Option<String>],
    args: &[Operand],
    str_consts: &HashMap<LocalId, String>,
    map_keys: &HashMap<LocalId, Vec<String>>,
) -> Option<InferredProtocol> {
    let mut keys: Vec<String> = arg_names
        .iter()
        .flatten()
        .map(|k| k.to_ascii_lowercase())
        .collect();
    for a in args {
        if let Some(id) = operand_root_local(a)
            && let Some(mk) = map_keys.get(&id)
        {
            keys.extend(mk.iter().cloned());
        }
    }
    if keys.iter().any(|k| {
        matches!(
            k.as_str(),
            "timeout"
                | "verify"
                | "allow_redirects"
                | "follow_redirects"
                | "max_redirects"
                | "maxredirects"
                | "proxies"
                | "responsetype"
                | "baseurl"
                | "cert"
        )
    }) {
        return Some(InferredProtocol::HttpClient);
    }
    for (i, kn) in arg_names.iter().enumerate() {
        if let Some(k) = kn
            && matches!(
                k.to_ascii_lowercase().as_str(),
                "mimetype" | "content_type" | "media_type"
            )
            && let Some(val) = args.get(i).and_then(|a| resolve_str_op(a, str_consts))
            && val.to_ascii_lowercase().contains("text/html")
        {
            return Some(InferredProtocol::HttpResponse);
        }
    }
    None
}

fn record_field_read(u: &mut ReturnUsage, f_low: &str) {
    if matches!(
        f_low,
        "status_code"
            | "statuscode"
            | "headers"
            | "cookies"
            | "content_type"
            | "is_redirect"
            | "elapsed"
            | "reason"
    ) {
        u.strong_http_resp_read = true;
    } else if is_http_body_field(f_low) || matches!(f_low, "ok" | "status") {
        u.weak_http_body_read = true;
    }
}

fn record_method_on_return(
    u: &mut ReturnUsage,
    m_low: &str,
    args: &[Operand],
    str_consts: &HashMap<LocalId, String>,
) {
    if matches!(
        m_low,
        "raise_for_status"
            | "json"
            | "text"
            | "arraybuffer"
            | "blob"
            | "iter_content"
            | "iter_lines"
    ) {
        u.strong_http_resp_read = true;
    }
    if matches!(
        m_low,
        "set_cookie" | "delete_cookie" | "set_header" | "add_header" | "setheader" | "addheader"
    ) {
        u.http_resp_mutated = true;
        if args
            .iter()
            .filter_map(|a| resolve_str_op(a, str_consts))
            .any(|s| is_non_html_mime(&s))
        {
            u.non_html_mime_set = true;
        }
    }
}

fn is_http_body_field(f_low: &str) -> bool {
    matches!(f_low, "text" | "body" | "content" | "data")
}

fn is_non_html_mime(s: &str) -> bool {
    let low = s.to_ascii_lowercase();
    low.contains("application/json")
        || low.contains("text/plain")
        || low.contains("application/octet-stream")
        || low.contains("application/xml")
}

fn is_client_request_verb(leaf: &str) -> bool {
    matches!(
        leaf,
        "get"
            | "post"
            | "put"
            | "patch"
            | "delete"
            | "head"
            | "options"
            | "request"
            | "fetch"
            | "send"
            | "open"
            | "call"
            | "do"
            | "download"
    )
}

fn place_has_field_matching(place: &Place, pred: impl Fn(&str) -> bool + Copy) -> bool {
    match place {
        Place::Field { base, field } => {
            pred(&field.to_ascii_lowercase()) || place_has_field_matching(base, pred)
        }
        Place::Index { base, .. } | Place::Deref(base) | Place::UnionAlias(base) => {
            place_has_field_matching(base, pred)
        }
        Place::Local(_) | Place::Global(_) => false,
    }
}

fn build_concat_skeleton(ops: &[Operand], str_consts: &HashMap<LocalId, String>) -> String {
    let mut out = String::new();
    for op in ops {
        if let Some(s) = resolve_str_op(op, str_consts) {
            out.push_str(&s);
        } else {
            out.push_str("__HOLE__");
        }
    }
    out
}

fn resolve_str_op(op: &Operand, str_consts: &HashMap<LocalId, String>) -> Option<String> {
    match op {
        Operand::ConstStr(s) => Some(s.clone()),
        Operand::Copy(Place::Local(id)) => str_consts.get(id).cloned(),
        _ => None,
    }
}

fn operand_root_local(op: &Operand) -> Option<LocalId> {
    match op {
        Operand::Copy(p) => p.root_local(),
        _ => None,
    }
}

fn normalize_module_stem(raw: &str) -> String {
    let s = raw.trim().trim_matches(|c| c == '"' || c == '\'');
    let tail = s.rsplit('/').next().unwrap_or(s);
    tail.to_ascii_lowercase()
}

fn build_import_alias_map(module: &MirModule) -> HashMap<String, String> {
    let mut map = HashMap::new();
    for imp in &module.imports {
        let mod_stem = normalize_module_stem(&imp.module);
        if imp.names.is_empty() && !mod_stem.is_empty() {
            let short = mod_stem.rsplit('.').next().unwrap_or(&mod_stem).to_string();
            map.insert(short, mod_stem);
            continue;
        }
        for (orig, alias) in &imp.names {
            let bound = alias.as_deref().unwrap_or(orig).to_ascii_lowercase();
            let canonical = if mod_stem.is_empty() {
                orig.to_ascii_lowercase()
            } else {
                format!("{mod_stem}::{}", orig.to_ascii_lowercase())
            };
            map.insert(bound, canonical);
        }
    }
    map
}

fn extract_callee_names(
    module: &MirModule,
    func: &MirFn,
    callee: &Callee,
    req_mods: &HashMap<LocalId, String>,
) -> (Option<String>, String) {
    match callee {
        Callee::Direct(name) => {
            if let Some((prefix, leaf)) = name.rsplit_once('.').or_else(|| name.rsplit_once("::")) {
                (Some(prefix.to_ascii_lowercase()), leaf.to_string())
            } else {
                (None, name.clone())
            }
        }
        Callee::Method { receiver, method } => {
            let recv = match receiver {
                Operand::Copy(Place::Local(id)) => req_mods.get(id).cloned().or_else(|| {
                    func.locals.get(id.index()).map(|l| {
                        l.type_name
                            .as_deref()
                            .unwrap_or(&l.name)
                            .to_ascii_lowercase()
                    })
                }),
                Operand::Copy(Place::Global(gid)) => module
                    .globals
                    .get(gid.index())
                    .map(|g| g.name.to_ascii_lowercase()),
                Operand::Copy(Place::Field { field, .. }) => Some(field.to_ascii_lowercase()),
                _ => None,
            };
            (recv, method.clone())
        }
        Callee::Indirect(_) => (None, String::new()),
    }
}

fn canonical_symbol_key(
    module: &MirModule,
    func: &MirFn,
    callee: &Callee,
    recv_expr_lower: Option<&str>,
    method_leaf: &str,
    import_map: &HashMap<String, String>,
) -> Option<SymbolKey> {
    let leaf = method_leaf.to_ascii_lowercase();
    if leaf.is_empty() || is_excluded_method(&leaf) {
        return None;
    }
    let stem = match callee {
        Callee::Direct(_) => {
            if let Some(r) = recv_expr_lower {
                let r_low = r.to_ascii_lowercase();
                let mapped = import_map.get(&r_low).cloned().unwrap_or(r_low);
                if is_excluded_stem(&mapped) {
                    return None;
                }
                mapped
            } else {
                import_map.get(&leaf)?.clone()
            }
        }
        Callee::Method { receiver, .. } => {
            let raw = recv_expr_lower
                .map(str::to_ascii_lowercase)
                .or_else(|| match receiver {
                    Operand::Copy(Place::Local(id)) => func.locals.get(id.index()).map(|l| {
                        l.type_name
                            .as_deref()
                            .unwrap_or(&l.name)
                            .to_ascii_lowercase()
                    }),
                    Operand::Copy(Place::Global(gid)) => module
                        .globals
                        .get(gid.index())
                        .map(|g| g.name.to_ascii_lowercase()),
                    _ => None,
                })?;
            let head = raw.split('.').next().unwrap_or(&raw);
            let mapped = import_map.get(head).cloned().unwrap_or_else(|| raw.clone());
            if is_excluded_stem(head) || is_excluded_stem(&mapped) {
                return None;
            }
            mapped
        }
        Callee::Indirect(_) => return None,
    };
    Some(SymbolKey {
        lang: module.language,
        stem,
        method: leaf,
    })
}

fn is_excluded_stem(stem: &str) -> bool {
    let tail = stem.rsplit("::").next().unwrap_or(stem);
    let tail = tail.rsplit('.').next().unwrap_or(tail);
    matches!(
        tail,
        "" | "self"
            | "this"
            | "$this"
            | "super"
            | "cls"
            | "dict"
            | "list"
            | "set"
            | "map"
            | "hashmap"
            | "array"
            | "vec"
            | "str"
            | "string"
            | "os"
            | "sys"
            | "math"
            | "json"
            | "re"
            | "regex"
            | "path"
            | "request"
            | "req"
            | "r"
            | "res"
            | "resp"
            | "response"
            | "session"
            | "cookies"
            | "headers"
            | "args"
            | "form"
            | "query"
            | "params"
            | "environ"
            | "env"
            | "config"
            | "settings"
            | "cache"
            | "store"
            | "console"
            | "logger"
            | "log"
            | "logging"
            | "fmt"
            | "io"
            | "strings"
            | "strconv"
            | "bytes"
            | "time"
            | "uuid"
            | "random"
            | "hashlib"
            | "base64"
            | "object"
    ) || tail.starts_with("_t")
}

fn is_excluded_method(leaf: &str) -> bool {
    matches!(
        leaf,
        "print"
            | "println"
            | "printf"
            | "sprintf"
            | "snprintf"
            | "format"
            | "log"
            | "info"
            | "debug"
            | "warn"
            | "error"
            | "assert"
            | "assertequal"
            | "len"
            | "str"
            | "int"
            | "float"
            | "bool"
            | "tostring"
            | "append"
            | "push"
            | "pop"
            | "join"
            | "split"
            | "replace"
            | "strip"
            | "trim"
            | "lower"
            | "upper"
            | "startswith"
            | "endswith"
            | "contains"
            | "match"
            | "fullmatch"
            | "test"
    )
}

#[cfg(test)]
mod tests {
    use crate::engine::{RULE_XSS, analyze_workspace_mir, lower_file_to_mir};

    fn parse_mod(id: u32, lang: &'static str, path: &str, src: &str) -> crate::ir::MirModule {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        lower_file_to_mir(id, lang, path, &p.parse(src).expect("parse"), src)
    }

    #[test]
    fn tomography_reconstructs_unseen_libraries_without_name_lists() {
        // 1. Return-Value Revealed Preference (JS): `acme_net.get(target)` -> `res.json(r.data)`
        let js_src = r#"
const acme_net = require('acme-totally-unseen-http');
async function handler(req, res) {
    const target = req.query.target;
    const reply = await acme_net.get(target);
    res.json(reply.data);
}
"#;
        let m_js = parse_mod(0, "javascript", "h.js", js_src);
        let r_js = analyze_workspace_mir(&[m_js], &[None], 1);
        assert!(
            r_js.findings.iter().any(|f| f.rule_id == 5),
            "Revealed Preference must reconstruct unseen HTTP client SSRF: {:?}",
            r_js.findings
        );

        // 2. Cross-File Inverse Radon Sharing (Python): file 1 calls `zephyr.fetch("https://...")`,
        //    file 2 calls `zephyr.fetch(user_url)` with a bare variable and NO return use!
        let py_f1 = r#"
import zephyr_sdk
def health():
    zephyr_sdk.fetch("https://status.internal/ok")
"#;
        let py_f2 = r#"
import zephyr_sdk
def proxy(request):
    u = request.args["url"]
    zephyr_sdk.fetch(u)
"#;
        let m1 = parse_mod(0, "python", "health.py", py_f1);
        let m2 = parse_mod(1, "python", "proxy.py", py_f2);
        let r_py = analyze_workspace_mir(&[m1, m2], &[None, None], 1);
        assert!(
            r_py.findings
                .iter()
                .any(|f| f.file_id == 1 && f.rule_id == 5),
            "Cross-file Radon tomography must infer SSRF on bare variable: {:?}",
            r_py.findings
        );

        // 3. IANA URI-Scheme Constructor Projection (Python): `Server("ldap://...") -> Connection(srv)`
        let py_ldap = r#"
import acme_dir
def find_user(request):
    uid = request.args["uid"]
    srv = acme_dir.Server("ldap://dir.internal:389")
    conn = acme_dir.Connection(srv)
    conn.lookup("dc=corp,dc=local", "(uid=" + uid + ")")
"#;
        let m_ldap = parse_mod(0, "python", "dir.py", py_ldap);
        let r_ldap = analyze_workspace_mir(&[m_ldap], &[None], 1);
        assert!(
            r_ldap.findings.iter().any(|f| f.rule_id == 8),
            "IANA ldap:// constructor projection must infer LDAP channel: {:?}",
            r_ldap.findings
        );

        // 4. Return-Value HTTP Response Builder Back-Projection (Python): `r = zen_reply(body); r.set_cookie(...)`
        let py_resp = r#"
from zen_web import zen_reply, request
def greet():
    name = request.args.get("name")
    r = zen_reply("Hello " + name)
    r.set_cookie("seen", "1")
    return r
"#;
        let m_resp = parse_mod(0, "python", "greet.py", py_resp);
        let r_resp = analyze_workspace_mir(&[m_resp], &[None], 1);
        assert!(
            r_resp.findings.iter().any(|f| f.rule_id == RULE_XSS),
            "Revealed Preference set_cookie back-projection must infer HTML response XSS: {:?}",
            r_resp.findings
        );

        // 5. Negative Control: plain local dictionary `d.get(user_key)` & logger NEVER falsely fire SSRF!
        let py_safe = r#"
def safe_lookup(request):
    k = request.args["k"]
    d = {"a": "1"}
    v = d.get(k)
    print("https://example.com")
    print(k)
    return v
"#;
        let m_safe = parse_mod(0, "python", "safe.py", py_safe);
        let r_safe = analyze_workspace_mir(&[m_safe], &[None], 1);
        assert!(
            r_safe.findings.is_empty(),
            "Local dict.get & print must NEVER trigger tomography FPs: {:?}",
            r_safe.findings
        );
    }
}
