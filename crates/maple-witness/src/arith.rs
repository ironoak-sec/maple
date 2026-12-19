//! Exact two's-complement concrete arithmetic, casts, and fault observation.

use ironoak_hir::{BinOp, UnaryOp};
use maple_ir::MirType;

use crate::value::{ConcreteVal, MAX_STR_LEN};
use crate::{FaultKind, ObservedFault};

pub fn int_bounds(bits: u8, signed: bool) -> (i128, i128) {
    MirType::Int { bits, signed }
        .int_bounds()
        .unwrap_or((i32::MIN as i128, i32::MAX as i128))
}

/// Wraps `val` to two's-complement representation in `(bits, signed)`.
pub fn wrap_int(val: i128, bits: u8, signed: bool) -> i128 {
    if bits == 0 || bits >= 128 {
        return val;
    }
    let mask = (1u128 << bits) - 1;
    let raw = (val as u128) & mask;
    if signed {
        let sign_bit = 1u128 << (bits - 1);
        if (raw & sign_bit) != 0 {
            (raw | !mask) as i128
        } else {
            raw as i128
        }
    } else {
        raw as i128
    }
}

fn resolve_int_ty(ty: &MirType, lhs: &ConcreteVal, rhs: &ConcreteVal) -> (u8, bool) {
    if let MirType::Int { bits, signed } = *ty {
        return (bits, signed);
    }
    match (lhs, rhs) {
        (ConcreteVal::Int(_, b1, s1), ConcreteVal::Int(_, b2, s2)) => (*b1.max(b2), *s1 && *s2),
        (ConcreteVal::Int(_, b, s), _) | (_, ConcreteVal::Int(_, b, s)) => (*b, *s),
        _ => (32, true),
    }
}

/// Evaluates a concrete binary operation, observing exact overflow/underflow/div-by-zero.
pub fn eval_binop(
    op: BinOp,
    lhs: &ConcreteVal,
    rhs: &ConcreteVal,
    ty: &MirType,
    span: (u32, u32),
    faults: &mut Vec<ObservedFault>,
) -> ConcreteVal {
    if matches!(lhs, ConcreteVal::Uninit) || matches!(rhs, ConcreteVal::Uninit) {
        faults.push(ObservedFault {
            kind: FaultKind::UninitRead,
            span,
            detail: format!("uninitialized operand in binary op {op:?}"),
        });
        return ConcreteVal::Unknown;
    }
    if matches!(lhs, ConcreteVal::Unknown) || matches!(rhs, ConcreteVal::Unknown) {
        return ConcreteVal::Unknown;
    }

    // String concatenation.
    if op == BinOp::Concat
        || (op == BinOp::Add && matches!((lhs, rhs), (ConcreteVal::Str(_), ConcreteVal::Str(_))))
    {
        if let (ConcreteVal::Str(a), ConcreteVal::Str(b)) = (lhs, rhs) {
            let mut s = format!("{a}{b}");
            s.truncate(MAX_STR_LEN);
            return ConcreteVal::Str(s);
        }
        return ConcreteVal::Unknown;
    }

    // Pointer arithmetic and comparisons.
    match (lhs, rhs, op) {
        (ConcreteVal::Ptr { region, offset }, rhs_v, BinOp::Add) => {
            return rhs_v
                .as_int()
                .map_or(ConcreteVal::Unknown, |n| ConcreteVal::Ptr {
                    region: *region,
                    offset: offset
                        .saturating_add(n.clamp(i64::MIN as i128, i64::MAX as i128) as i64),
                });
        }
        (ConcreteVal::Ptr { region, offset }, rhs_v, BinOp::Sub) => {
            return rhs_v
                .as_int()
                .map_or(ConcreteVal::Unknown, |n| ConcreteVal::Ptr {
                    region: *region,
                    offset: offset
                        .saturating_sub(n.clamp(i64::MIN as i128, i64::MAX as i128) as i64),
                });
        }
        (
            ConcreteVal::Ptr {
                region: r1,
                offset: o1,
            },
            ConcreteVal::Ptr {
                region: r2,
                offset: o2,
            },
            BinOp::Eq,
        ) => {
            return ConcreteVal::Bool(r1 == r2 && o1 == o2);
        }
        (
            ConcreteVal::Ptr {
                region: r1,
                offset: o1,
            },
            ConcreteVal::Ptr {
                region: r2,
                offset: o2,
            },
            BinOp::Ne,
        ) => {
            return ConcreteVal::Bool(r1 != r2 || o1 != o2);
        }
        (ConcreteVal::Ptr { .. }, ConcreteVal::Null, BinOp::Eq)
        | (ConcreteVal::Null, ConcreteVal::Ptr { .. }, BinOp::Eq) => {
            return ConcreteVal::Bool(false);
        }
        (ConcreteVal::Ptr { .. }, ConcreteVal::Null, BinOp::Ne)
        | (ConcreteVal::Null, ConcreteVal::Ptr { .. }, BinOp::Ne) => {
            return ConcreteVal::Bool(true);
        }
        (ConcreteVal::Null, ConcreteVal::Null, BinOp::Eq) => return ConcreteVal::Bool(true),
        (ConcreteVal::Null, ConcreteVal::Null, BinOp::Ne) => return ConcreteVal::Bool(false),
        (ConcreteVal::Ptr { .. }, ConcreteVal::Int(n, _, _), op) => {
            let lhs_addr = 0x1000i128;
            return eval_cmp(op, lhs_addr, *n).map_or(ConcreteVal::Unknown, ConcreteVal::Bool);
        }
        (ConcreteVal::Int(n, _, _), ConcreteVal::Ptr { .. }, op) => {
            return eval_cmp(op, *n, 0x1000i128).map_or(ConcreteVal::Unknown, ConcreteVal::Bool);
        }
        (ConcreteVal::Null, ConcreteVal::Int(n, _, _), op) => {
            return eval_cmp(op, 0, *n).map_or(ConcreteVal::Unknown, ConcreteVal::Bool);
        }
        (ConcreteVal::Int(n, _, _), ConcreteVal::Null, op) => {
            return eval_cmp(op, *n, 0).map_or(ConcreteVal::Unknown, ConcreteVal::Bool);
        }
        (ConcreteVal::Str(a), ConcreteVal::Str(b), BinOp::Eq) => return ConcreteVal::Bool(a == b),
        (ConcreteVal::Str(a), ConcreteVal::Str(b), BinOp::Ne) => return ConcreteVal::Bool(a != b),
        (ConcreteVal::Bool(a), ConcreteVal::Bool(b), BinOp::Eq) => {
            return ConcreteVal::Bool(a == b);
        }
        (ConcreteVal::Bool(a), ConcreteVal::Bool(b), BinOp::Ne) => {
            return ConcreteVal::Bool(a != b);
        }
        (a, b, BinOp::And) => {
            return match (a.as_truthy(), b.as_truthy()) {
                (Some(x), Some(y)) => ConcreteVal::Bool(x && y),
                _ => ConcreteVal::Unknown,
            };
        }
        (a, b, BinOp::Or) => {
            return match (a.as_truthy(), b.as_truthy()) {
                (Some(x), Some(y)) => ConcreteVal::Bool(x || y),
                _ => ConcreteVal::Unknown,
            };
        }
        _ => {}
    }

    // Floating-point arithmetic.
    if matches!(
        (lhs, rhs),
        (ConcreteVal::Float(_), _) | (_, ConcreteVal::Float(_))
    ) {
        let to_f = |v: &ConcreteVal| match v {
            ConcreteVal::Float(x) => Some(*x),
            ConcreteVal::Int(i, _, _) => Some(*i as f64),
            _ => None,
        };
        let (Some(a), Some(b)) = (to_f(lhs), to_f(rhs)) else {
            return ConcreteVal::Unknown;
        };
        return match op {
            BinOp::Add => ConcreteVal::Float(a + b),
            BinOp::Sub => ConcreteVal::Float(a - b),
            BinOp::Mul => ConcreteVal::Float(a * b),
            BinOp::Div => {
                if b == 0.0 {
                    faults.push(ObservedFault {
                        kind: FaultKind::DivByZero,
                        span,
                        detail: "floating-point division by zero".to_string(),
                    });
                    ConcreteVal::Unknown
                } else {
                    ConcreteVal::Float(a / b)
                }
            }
            BinOp::Eq => ConcreteVal::Bool(a == b),
            BinOp::Ne => ConcreteVal::Bool(a != b),
            BinOp::Lt => ConcreteVal::Bool(a < b),
            BinOp::Le => ConcreteVal::Bool(a <= b),
            BinOp::Gt => ConcreteVal::Bool(a > b),
            BinOp::Ge => ConcreteVal::Bool(a >= b),
            _ => ConcreteVal::Unknown,
        };
    }

    let (Some(a), Some(b)) = (lhs.as_int(), rhs.as_int()) else {
        return ConcreteVal::Unknown;
    };
    if let Some(cmp) = eval_cmp(op, a, b) {
        return ConcreteVal::Bool(cmp);
    }

    let (bits, signed) = resolve_int_ty(ty, lhs, rhs);
    let (ty_min, ty_max) = int_bounds(bits, signed);
    let raw = match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div | BinOp::Mod => {
            if b == 0 {
                faults.push(ObservedFault {
                    kind: FaultKind::DivByZero,
                    span,
                    detail: format!("{a} {op:?} 0"),
                });
                return ConcreteVal::Unknown;
            }
            if signed && a == ty_min && b == -1 {
                faults.push(ObservedFault {
                    kind: FaultKind::IntOverflow,
                    span,
                    detail: format!("{a} {op:?} -1 overflows {bits}-bit signed int"),
                });
                return ConcreteVal::Int(wrap_int(a, bits, signed), bits, signed);
            }
            if op == BinOp::Div {
                a.checked_div(b)
            } else {
                a.checked_rem(b)
            }
        }
        BinOp::BitAnd => Some(a & b),
        BinOp::BitOr => Some(a | b),
        BinOp::BitXor => Some(a ^ b),
        BinOp::Shl if b >= 0 && b < bits as i128 => Some(a.wrapping_shl(b as u32)),
        BinOp::Shr if b >= 0 && b < bits as i128 => Some(a.wrapping_shr(b as u32)),
        BinOp::Shl | BinOp::Shr => return ConcreteVal::Unknown,
        _ => return ConcreteVal::Unknown,
    };

    let Some(res) = raw else {
        let kind = if (op == BinOp::Sub && b > 0) || (a < 0 && b < 0 && op == BinOp::Add) {
            FaultKind::IntUnderflow
        } else {
            FaultKind::IntOverflow
        };
        faults.push(ObservedFault {
            kind,
            span,
            detail: format!("{a} {op:?} {b} exceeds i128 bounds for {bits}-bit int"),
        });
        return ConcreteVal::Int(wrap_int(a, bits, signed), bits, signed);
    };

    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
        if res > ty_max {
            faults.push(ObservedFault {
                kind: FaultKind::IntOverflow,
                span,
                detail: format!("{a} {op:?} {b} = {res} > {ty_max}"),
            });
        } else if res < ty_min {
            faults.push(ObservedFault {
                kind: FaultKind::IntUnderflow,
                span,
                detail: format!("{a} {op:?} {b} = {res} < {ty_min}"),
            });
        }
    }
    ConcreteVal::Int(wrap_int(res, bits, signed), bits, signed)
}

fn eval_cmp(op: BinOp, a: i128, b: i128) -> Option<bool> {
    match op {
        BinOp::Eq => Some(a == b),
        BinOp::Ne => Some(a != b),
        BinOp::Lt => Some(a < b),
        BinOp::Le => Some(a <= b),
        BinOp::Gt => Some(a > b),
        BinOp::Ge => Some(a >= b),
        _ => None,
    }
}

/// Evaluates a concrete unary operation.
pub fn eval_unop(
    op: UnaryOp,
    val: &ConcreteVal,
    ty: &MirType,
    span: (u32, u32),
    faults: &mut Vec<ObservedFault>,
) -> ConcreteVal {
    if matches!(val, ConcreteVal::Uninit) {
        faults.push(ObservedFault {
            kind: FaultKind::UninitRead,
            span,
            detail: format!("uninitialized operand in unary op {op:?}"),
        });
        return ConcreteVal::Unknown;
    }
    if matches!(val, ConcreteVal::Unknown) {
        return ConcreteVal::Unknown;
    }
    match op {
        UnaryOp::Not => val
            .as_truthy()
            .map_or(ConcreteVal::Unknown, |b| ConcreteVal::Bool(!b)),
        UnaryOp::Plus => val.clone(),
        UnaryOp::BitNot => match val {
            ConcreteVal::Int(v, bits, signed) => {
                ConcreteVal::Int(wrap_int(!*v, *bits, *signed), *bits, *signed)
            }
            _ => ConcreteVal::Unknown,
        },
        UnaryOp::Neg => match val {
            ConcreteVal::Float(x) => ConcreteVal::Float(-*x),
            ConcreteVal::Int(v, b, s) => {
                let (bits, signed) = if let MirType::Int { bits, signed } = *ty {
                    (bits, signed)
                } else {
                    (*b, *s)
                };
                let (ty_min, _) = int_bounds(bits, signed);
                if signed && *v == ty_min {
                    faults.push(ObservedFault {
                        kind: FaultKind::IntOverflow,
                        span,
                        detail: format!("-({v}) overflows {bits}-bit signed int"),
                    });
                    ConcreteVal::Int(wrap_int(*v, bits, signed), bits, signed)
                } else {
                    ConcreteVal::Int(wrap_int(v.wrapping_neg(), bits, signed), bits, signed)
                }
            }
            _ => ConcreteVal::Unknown,
        },
    }
}

/// Evaluates a concrete cast while preserving pointer sentinel comparisons cleanly.
pub fn eval_cast(val: &ConcreteVal, dst_ty: &MirType) -> ConcreteVal {
    match (val, dst_ty) {
        (ConcreteVal::Unknown, _) => ConcreteVal::Unknown,
        (ConcreteVal::Uninit, _) => ConcreteVal::Uninit,
        (ConcreteVal::Int(0, _, _), MirType::Ptr { .. }) => ConcreteVal::Null,
        (ConcreteVal::Int(v, _, _), MirType::Ptr { .. }) => ConcreteVal::Int(*v, 64, true),
        (ConcreteVal::Int(v, _, _), MirType::Int { bits, signed }) => {
            ConcreteVal::Int(wrap_int(*v, *bits, *signed), *bits, *signed)
        }
        (ConcreteVal::Bool(b), MirType::Int { bits, signed }) => {
            ConcreteVal::Int(i128::from(*b), *bits, *signed)
        }
        (ConcreteVal::Float(x), MirType::Int { bits, signed }) => {
            ConcreteVal::Int(wrap_int(*x as i128, *bits, *signed), *bits, *signed)
        }
        (ConcreteVal::Int(v, _, _), MirType::Float { .. }) => ConcreteVal::Float(*v as f64),
        (ConcreteVal::Null, MirType::Int { bits, signed }) => ConcreteVal::Int(0, *bits, *signed),
        (v, MirType::Bool) => v
            .as_truthy()
            .map_or(ConcreteVal::Unknown, ConcreteVal::Bool),
        _ => val.clone(),
    }
}
