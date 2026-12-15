//! Polyglot numeric/buffer/tuple/short-circuit/Rust ops:
//! - Dynamic short-circuit `a or b` / `a || b` / `a ?? b` value preservation
//! - Go `strconv.ParseInt`/`ParseUint`/`Atoi`/`ParseFloat` 2-tuples & primitive casts
//! - JS/TS unbounded typed-buffer allocation (`ArrayBuffer`, `Uint8Array`, `Buffer.alloc*`) & `Math.trunc`
//! - Rust `data.parse()` (with/without turbofish), `.unwrap*()`, and `vec![elem; count]` bounds

use maple_vm::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, Callee, LocalId, MirFn, MirInstKind, MirType, Operand, Place, Rvalue};
use crate::state::val::ChannelKind;
use crate::state::{InitState, MirState, MirVal, NumInterval, PtrVal, RegionLife, StrDomain};

use super::exec::ExecState;
use super::exec_ops::build_parsed_numeric_val;
use super::helpers::{i64_type, u64_type};
use super::{CallCtx, FnAnalyzer, MirTraceStep, RULE_UNCONTROLLED_ALLOC, ResolvedCalleeInfo};

const EXT_LIM: i128 = 10_000_000;
const BIG_LIM: i128 = 100_000_000;
const UNWRAP_M: &str = "unwrap unwrap_or unwrap_or_default unwrap_or_else expect";
const JS_BUFS: &str = "arraybuffer sharedarraybuffer uint8array int8array uint8clampedarray \
    int16array uint16array int32array uint32array float32array float64array bigint64array biguint64array";

/// Preserves value-returning short-circuit `a or b` / `a || b` / `a ?? b` in dynamic languages,
/// keeping `lhs`'s `StrDomain`, `channel`, and `ptr` instead of collapsing to `MirType::Bool`.
pub(super) fn preserve_short_circuit_or_val(l: &str, a: &MirVal, b: &MirVal) -> Option<MirVal> {
    let ok = tok("python javascript typescript ruby php php_only", l);
    let pure_b = matches!((&a.ty, &b.ty), (MirType::Bool, MirType::Bool))
        && (a.str_dom.source_bits | b.str_dom.source_bits) == 0
        && matches!(
            (a.channel, b.channel),
            (ChannelKind::None, ChannelKind::None)
        )
        && a.ptr.is_none()
        && b.ptr.is_none();
    if !ok || pure_b {
        return None;
    }
    if a.definitely_null
        || a.num.exact_val() == Some(0)
        || a.str_dom.exact_lit.as_deref() == Some("")
    {
        return Some(b.clone());
    }
    let mut o = a.join(b);
    if !b.may_be_null && !b.definitely_null {
        (o.may_be_null, o.definitely_null) = (false, false);
    }
    o.num.external = a.num.external || b.num.external || o.str_dom.source_bits != 0;
    Some(o)
}

/// Unwraps Rust `Option`/`Result` (`.unwrap()`, `.unwrap_or(def)`, `.unwrap_or_default()`,
/// `.unwrap_or_else(...)`, `.expect(...)`), preserving `num.external`, interval, `str_dom`, `ptr`, `channel`.
pub(super) fn unwrap_option_result_val(
    rv: &MirVal,
    leaf: &str,
    def: Option<&MirVal>,
    mir: &MirState,
) -> Option<MirVal> {
    if !tok(UNWRAP_M, leaf) {
        return None;
    }
    let mut o = rv.clone();
    o.str_dom = mir.resolve_str_domain(rv);
    (o.may_be_null, o.definitely_null, o.init) = (false, false, InitState::Init);
    if leaf == "unwrap_or"
        && let Some(d) = def
    {
        if rv.ty.is_numeric() {
            if rv.num.is_known && d.num.is_known {
                let (lo, hi) = (rv.num.lo.min(d.num.lo), rv.num.hi.max(d.num.hi));
                let ext = rv.num.external || d.num.external;
                o.num = NumInterval::range(lo, hi, rv.ty.clone(), ext);
                o.num.sym = rv.num.sym.clone();
            } else {
                o.num.external |= d.num.external;
            }
            if let (Some(x), Some(y)) = (&rv.flt, &d.flt) {
                o.flt = Some(x.join(y));
            }
        } else {
            o.str_dom = o.str_dom.join(&mir.resolve_str_domain(d));
            o.num.external |= d.num.external;
            o.channel = o.channel.join(d.channel);
            o.ptr = o.ptr.or_else(|| d.ptr.clone());
        }
    }
    o.num.external |= o.str_dom.source_bits != 0;
    Some(o)
}

impl<'a> FnAnalyzer<'a> {
    /// Universal dispatcher for Go `strconv` tuples & casts, JS/TS typed buffers & `Math.trunc`,
    /// and Rust `.parse()` / `.unwrap*()` / `vec![elem; count]`.
    pub(super) fn try_exec_polyglot_op(
        &mut self,
        info: &ResolvedCalleeInfo,
        call: &CallCtx<'_>,
        s: &mut ExecState,
    ) -> bool {
        let (lang, av, sp) = (self.module.language, call.arg_vals, call.span);
        let leaf = info.method_leaf.to_ascii_lowercase();
        let full = info.full_callee.to_ascii_lowercase();
        let rl = info.recv_expr_lower.as_deref();
        let rc = match call.callee {
            Callee::Method { receiver, .. } => Some(receiver),
            _ => None,
        };
        let sym = || call.dest.map(|d| format!("local_{}", d.0));

        // 1. Go `strconv.ParseInt`/`ParseUint`/`Atoi`/`ParseFloat` 2-tuples & Go numeric casts.
        if lang == "go" && !av.is_empty() {
            let is_sc = full.contains("strconv.") || rl == Some("strconv");
            if is_sc && tok("parseint parseuint atoi parsefloat", &leaf) {
                let w = |i: usize| {
                    av.get(i)?
                        .num
                        .exact_val()
                        .and_then(|n| u8::try_from(n).ok())
                };
                let ty = match leaf.as_str() {
                    "atoi" => i64_type(),
                    "parseint" => int_w(w(2), true),
                    "parseuint" => int_w(w(2), false),
                    _ => MirType::Float {
                        bits: if w(1) == Some(32) { 32 } else { 64 },
                    },
                };
                let v0 =
                    build_parsed_numeric_val(ty, is_ext(&av[0], s), false, av.first(), s, sym());
                let mut err = MirVal::unknown(MirType::Aggregate);
                err.may_be_null = true;
                return self.put_reg(call, (None, None), vec![v0, err], s);
            }
            if av.len() == 1
                && rc.is_none()
                && let Some(ty) = parse_prim(&leaf)
            {
                let (mut c, _) = av[0].cast_to(ty);
                c.num.external |= is_ext(&av[0], s);
                return self.put_poly(call, c, s);
            }
        }

        // 2. JS/TS unbounded typed-buffer alloc & `Math.trunc`/`floor`/`ceil`/`round`.
        if matches!(lang, "javascript" | "typescript") {
            let cls = info
                .recv_class_hint
                .as_deref()
                .map_or_else(|| leaf.clone(), str::to_ascii_lowercase);
            let is_ta = call.is_new && tok(JS_BUFS, &cls);
            let is_buf = !call.is_new
                && tok("alloc allocunsafe allocunsafeslow", &leaf)
                && (full.contains("buffer.") || rl == Some("buffer"));
            if is_ta || is_buf {
                let lbl = if is_ta {
                    info.recv_class_hint.as_deref().unwrap_or(&info.method_leaf)
                } else {
                    &info.full_callee
                };
                if let Some(n) = av.first() {
                    self.check_buf_alloc(n, lbl, s, sp);
                }
                if is_buf {
                    let cap = av.first().filter(|v| v.num.is_known).map(|v| v.num.clone());
                    self.put_reg(call, (cap, Some("Buffer")), Vec::new(), s);
                }
                return true;
            }
            if tok("trunc floor ceil round", &leaf) && av.len() == 1 {
                return self.put_poly(
                    call,
                    eval_js_round(&leaf, &av[0], is_ext(&av[0], s), sym()),
                    s,
                );
            }
        }

        // 3. Rust `data.parse()` (with/without turbofish), `.unwrap*()`, and `vec![elem; count]`.
        if lang == "rust" {
            if leaf == "parse"
                && call.args.is_empty()
                && let Some(op) = rc
                && let Some(ty) = infer_rust_parse_ty(self.func, &full, call.dest)
            {
                let rv = self.eval_operand(op, s, sp).0;
                let v = build_parsed_numeric_val(ty, is_ext(&rv, s), false, Some(&rv), s, sym());
                return self.put_poly(call, v, s);
            }
            if tok(UNWRAP_M, &leaf)
                && let Some(op) = rc
            {
                let rv = self.eval_operand(op, s, sp).0;
                if let Some(u) = unwrap_option_result_val(&rv, &leaf, av.first(), &s.mir) {
                    return self.put_poly(call, u, s);
                }
            }
            if matches!(leaf.as_str(), "vec!" | "vec")
                && let Some(cnt) = self.rust_vec_count(call, s)
            {
                self.check_buf_alloc(&cnt, "vec!", s, sp);
                let cap = cnt.num.is_known.then_some(cnt.num);
                return self.put_reg(call, (cap, Some("Vec")), Vec::new(), s);
            }
        }
        false
    }

    fn rust_vec_count(&self, call: &CallCtx<'_>, s: &ExecState) -> Option<MirVal> {
        let p = (call.args.len() == 1).then(|| self.operand_expr_path(&call.args[0]))??;
        let rhs = p.rsplit_once(';')?.1.trim();
        let digs: String = rhs.chars().filter(|&c| c != '_').collect();
        if let Ok(n) = digs
            .trim_end_matches(|c: char| c.is_ascii_alphabetic())
            .parse::<i128>()
        {
            return Some(MirVal::from_int(n, u64_type()));
        }
        let find = |k: &str| {
            let l = self.func.locals.iter().rev().find(|l| l.name == k)?;
            s.mir.locals.get(l.id.index()).cloned()
        };
        find(rhs).or_else(|| {
            rhs.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .filter(|t| !t.is_empty())
                .find_map(|t| find(t).filter(|v| v.num.external))
        })
    }

    fn check_buf_alloc(&mut self, n: &MirVal, lbl: &str, s: &ExecState, sp: (u32, u32)) {
        if n.ptr.is_some() || matches!(n.ty, MirType::Str) || n.str_dom.exact_lit.is_some() {
            return;
        }
        let ext_u = is_ext(n, s) && (!n.num.is_known || n.num.hi > EXT_LIM);
        let big_f = n
            .flt
            .as_ref()
            .and_then(|f| f.val)
            .is_some_and(|v| v >= BIG_LIM as f64);
        if !ext_u && !((n.num.is_known && n.num.lo >= BIG_LIM) || big_f) {
            return;
        }
        let extra: Vec<_> = ext_u
            .then_some(n.num.sym.as_ref())
            .flatten()
            .map(|k| SmtAtom::LinearCmp {
                lhs: LinearExpr::from_var(SmtVar(k.clone())),
                op: CmpOp::Gt,
                rhs: EXT_LIM,
            })
            .into_iter()
            .collect();
        if s.mir.is_fault_feasible(&extra) {
            let tr = vec![MirTraceStep {
                file_id: self.module.file_id,
                span: sp,
                label: format!("unbounded `{lbl}` allocation"),
            }];
            let msg = format!("Unbounded buffer allocation size passed to `{lbl}`.");
            let wit = format!(
                "allocation size upper bound {} exceeds safe limit",
                n.num.hi
            );
            self.emit_finding(RULE_UNCONTROLLED_ALLOC, sp, msg, wit, true, tr);
        } else {
            self.refuted_count += 1;
        }
    }

    fn put_poly(&self, c: &CallCtx<'_>, v: MirVal, s: &mut ExecState) -> bool {
        if let Some(d) = c.dest {
            let _ = s.mir.write_place(&Place::Local(d), v, c.span, self.module);
        }
        true
    }

    fn put_reg(
        &self,
        c: &CallCtx<'_>,
        meta: (Option<NumInterval>, Option<&str>),
        els: Vec<MirVal>,
        s: &mut ExecState,
    ) -> bool {
        let cap = meta.0.or_else(|| {
            (!els.is_empty()).then(|| NumInterval::exact(els.len() as i128, u64_type()))
        });
        let cls = meta.1.map(String::from);
        if let Some(id) = s
            .mir
            .alloc_region(AllocKind::Object, 1, cap, None, cls, c.span)
        {
            let r = &mut s.mir.regions[id.index()];
            for (i, v) in els.into_iter().enumerate() {
                r.write_elem(&NumInterval::exact(i as i128, i64_type()), v);
            }
            (r.life, r.init) = (RegionLife::Alive, InitState::Init);
            let mut o = MirVal::from_ptr(PtrVal::new(id), MirType::Aggregate);
            (o.may_be_null, o.definitely_null) = (false, false);
            self.put_poly(c, o, s);
        }
        true
    }
}

fn tok(list: &str, needle: &str) -> bool {
    list.split(' ').any(|x| x == needle)
}

fn is_ext(v: &MirVal, s: &ExecState) -> bool {
    s.mir.resolve_str_domain(v).source_bits != 0
        || v.num.external
        || v.flt.as_ref().is_some_and(|f| f.external)
        || v.channel == ChannelKind::InputHttp
}

fn int_w(b: Option<u8>, signed: bool) -> MirType {
    let bits = b.filter(|x| matches!(x, 8 | 16 | 32 | 64)).unwrap_or(64);
    MirType::Int { bits, signed }
}

fn eval_js_round(leaf: &str, a0: &MirVal, ext: bool, sym: Option<String>) -> MirVal {
    if let Some(f) = a0.flt.as_ref().and_then(|x| x.val)
        && f.is_finite()
    {
        let r = match leaf {
            "floor" => f.floor(),
            "ceil" => f.ceil(),
            "round" => f.round(),
            _ => f.trunc(),
        };
        return MirVal::from_int(r as i128, i64_type());
    }
    let ty = int_w(Some(32), true);
    let mut o = if ext && !a0.num.is_known {
        MirVal::tainted_int(ty, sym.clone())
    } else {
        let mut v = MirVal::unknown(ty);
        v.str_dom = StrDomain::numeric_clean();
        if a0.num.is_known {
            (v.num, v.num.external) = (a0.num.clone(), a0.num.external || ext);
        }
        v
    };
    o.num.sym = o.num.sym.or(sym);
    o
}

fn parse_prim(t: &str) -> Option<MirType> {
    const T: &str = "i8 u8 i16 u16 i32 u32 i64 u64 isize usize f32 f64 \
        int8 uint8 byte int16 uint16 int32 rune uint32 int uint int64 uint64 uintptr float32 float64";
    tok(T, t).then(|| MirType::from_type_str("go", t))
}

fn infer_rust_parse_ty(func: &MirFn, full: &str, dest: Option<LocalId>) -> Option<MirType> {
    let toks = "f32 f64 i8 u8 i16 u16 i32 u32 i64 isize u64 usize";
    if let Some((_, t)) = full.rsplit_once("parse")
        && let Some(ty) = toks.split(' ').find(|k| t.contains(k)).and_then(parse_prim)
    {
        return Some(ty);
    }
    let mut cur = dest?;
    if func
        .locals
        .get(cur.index())
        .is_some_and(|l| l.ty.is_numeric())
    {
        return Some(func.locals[cur.index()].ty.clone());
    }
    let op_loc = |o: &Operand| match o {
        Operand::Copy(Place::Local(id)) => Some(*id),
        _ => None,
    };
    for _ in 0..4 {
        let next = func.blocks.iter().flat_map(|b| &b.insts).find_map(|i| {
            let (d, s, ok) = match &i.kind {
                MirInstKind::Assign {
                    dest,
                    rvalue: Rvalue::Use(o),
                } => (*dest, op_loc(o)?, true),
                MirInstKind::Store {
                    place: Place::Local(d),
                    value,
                } => (*d, op_loc(value)?, true),
                MirInstKind::Call {
                    dest: Some(d),
                    callee: Callee::Method { receiver, method },
                    ..
                } => (
                    *d,
                    op_loc(receiver)?,
                    tok(UNWRAP_M, method) || method == "ok",
                ),
                _ => return None,
            };
            (s == cur && ok).then_some(d)
        });
        let Some(id) = next else { break };
        if func
            .locals
            .get(id.index())
            .is_some_and(|l| l.ty.is_numeric())
        {
            return Some(func.locals[id.index()].ty.clone());
        }
        cur = id;
    }
    None
}

#[cfg(test)]
mod tests {
    use maple_abi::{ALL_INJECTION_HAZ, BIT_HTTP_PARAM};

    use super::*;
    use crate::engine::{RULE_INT_OVERFLOW, analyze_workspace_mir, lower_file_to_mir};

    fn has(l: &'static str, s: &str, rule: u32) -> bool {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(l).expect("lang"));
        let m = lower_file_to_mir(0, l, "s", &p.parse(s).expect("parse"), s);
        analyze_workspace_mir(&[m], &[None], 1)
            .findings
            .iter()
            .any(|f| f.rule_id == rule)
    }

    #[test]
    fn polyglot_ops_unit_and_e2e() {
        let req = MirVal::tainted_str(BIT_HTTP_PARAM, ALL_INJECTION_HAZ, None, None)
            .with_channel(ChannelKind::InputHttp);
        let j = preserve_short_circuit_or_val("python", &req, &MirVal::from_string("{}")).unwrap();
        assert!(
            j.channel == ChannelKind::InputHttp && j.str_dom.source_bits != 0 && j.num.external
        );
        assert!(preserve_short_circuit_or_val("java", &req, &MirVal::from_string("{}")).is_none());
        let u32_t = int_w(Some(32), false);
        let tv = MirVal::tainted_int(u32_t.clone(), Some("local_1".into()));
        let z = MirVal::from_int(0, i64_type());
        let u = unwrap_option_result_val(&tv, "unwrap_or", Some(&z), &MirState::default()).unwrap();
        assert!(u.ty == u32_t && u.num.external && u.num.hi == i128::from(u32::MAX));
        let go = "package p\nimport \"strconv\"\nfunc f(s string) int32 { q, _ := strconv.ParseInt(s, 10, 32); var x int32 = int32(q); return x * 129999 }";
        let j1 = "function f(req){const n=parseInt(req.query.n,10);return new ArrayBuffer(n);}";
        let j2 =
            "function f(req){const n=Math.trunc(Number(req.query.n));return new Uint8Array(n);}";
        let j3 = "function f(req){const n=parseInt(req.query.n,10);if(n>=0&&n<=1024){return Buffer.alloc(n);}}";
        let j4 = "function f(){return Buffer.allocUnsafe(200000000);}";
        let r1 = "fn f(data: &str) { let requested: u32 = data.parse().unwrap_or(0); let count = (requested * 4096) as usize; let _buf: Vec<u8> = vec![0u8; count]; }";
        let r2 = "fn f(data: &str) { let requested: u32 = data.parse().unwrap_or(0); if requested <= 64 { let count = (requested * 4096) as usize; let _buf: Vec<u8> = vec![0u8; count]; } }";
        let a = RULE_UNCONTROLLED_ALLOC;
        assert!(has("go", go, RULE_INT_OVERFLOW) && has("javascript", j1, a));
        assert!(has("javascript", j2, a) && !has("javascript", j3, a) && has("javascript", j4, a));
        assert!(has("rust", r1, RULE_INT_OVERFLOW) && has("rust", r1, a) && !has("rust", r2, a));
    }
}
