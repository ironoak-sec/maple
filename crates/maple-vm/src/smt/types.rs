//! Core public types for the combined EUF + LIA + String SMT micro-solver.

use std::collections::{BTreeMap, HashMap};

/// Symbolic variable identifier in the SMT micro-solver.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SmtVar(pub String);

impl SmtVar {
    /// Returns the canonical LIA length variable `__len__<var>` linked to a string variable.
    #[inline]
    pub(super) fn len_var(&self) -> Self {
        Self(format!("__len__{}", self.0))
    }
}

/// Comparison operator for linear integer and string-length atoms.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CmpOp {
    /// Logical negation of the comparison operator.
    #[inline]
    pub const fn negate(self) -> Self {
        match self {
            Self::Eq => Self::Ne,
            Self::Ne => Self::Eq,
            Self::Lt => Self::Ge,
            Self::Le => Self::Gt,
            Self::Gt => Self::Le,
            Self::Ge => Self::Lt,
        }
    }

    /// Evaluates `lhs <self> rhs`.
    #[inline]
    pub const fn eval(self, lhs: i128, rhs: i128) -> bool {
        match self {
            Self::Eq => lhs == rhs,
            Self::Ne => lhs != rhs,
            Self::Lt => lhs < rhs,
            Self::Le => lhs <= rhs,
            Self::Gt => lhs > rhs,
            Self::Ge => lhs >= rhs,
        }
    }
}

/// Canonical linear integer expression `sum(c_i * x_i) + constant`.
///
/// Zero-coefficient entries are dropped by all algebraic operations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LinearExpr {
    pub terms: BTreeMap<SmtVar, i128>,
    pub constant: i128,
}

impl LinearExpr {
    /// The constant zero expression `0`.
    #[inline]
    pub fn zero() -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: 0,
        }
    }

    /// Constant expression `k`.
    #[inline]
    pub fn from_const(k: i128) -> Self {
        Self {
            terms: BTreeMap::new(),
            constant: k,
        }
    }

    /// Single-variable expression `1 * v`.
    #[inline]
    pub fn from_var(v: SmtVar) -> Self {
        let mut terms = BTreeMap::new();
        terms.insert(v, 1);
        Self { terms, constant: 0 }
    }

    /// Checked addition `self + other`. Returns `None` on `i128` overflow.
    pub fn add(&self, other: &Self) -> Option<Self> {
        let constant = self.constant.checked_add(other.constant)?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c != 0 {
                terms.insert(v.clone(), c);
            }
        }
        for (v, &c) in &other.terms {
            if c == 0 {
                continue;
            }
            let sum = match terms.get(v) {
                Some(&prev) => prev.checked_add(c)?,
                None => c,
            };
            if sum == 0 {
                terms.remove(v);
            } else {
                terms.insert(v.clone(), sum);
            }
        }
        Some(Self { terms, constant })
    }

    /// Checked subtraction `self - other`. Returns `None` on `i128` overflow.
    pub fn sub(&self, other: &Self) -> Option<Self> {
        let constant = self.constant.checked_sub(other.constant)?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c != 0 {
                terms.insert(v.clone(), c);
            }
        }
        for (v, &c) in &other.terms {
            if c == 0 {
                continue;
            }
            let diff = match terms.get(v) {
                Some(&prev) => prev.checked_sub(c)?,
                None => 0_i128.checked_sub(c)?,
            };
            if diff == 0 {
                terms.remove(v);
            } else {
                terms.insert(v.clone(), diff);
            }
        }
        Some(Self { terms, constant })
    }

    /// Checked scalar multiplication `k * self`. Returns `None` on `i128` overflow.
    pub fn scale(&self, k: i128) -> Option<Self> {
        if k == 0 {
            return Some(Self::zero());
        }
        let constant = self.constant.checked_mul(k)?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c == 0 {
                continue;
            }
            let scaled = c.checked_mul(k)?;
            if scaled != 0 {
                terms.insert(v.clone(), scaled);
            }
        }
        Some(Self { terms, constant })
    }

    /// Checked negation `-self`. Returns `None` on `i128` overflow (e.g. `i128::MIN`).
    #[inline]
    pub fn negate(&self) -> Option<Self> {
        let constant = self.constant.checked_neg()?;
        let mut terms = BTreeMap::new();
        for (v, &c) in &self.terms {
            if c == 0 {
                continue;
            }
            terms.insert(v.clone(), c.checked_neg()?);
        }
        Some(Self { terms, constant })
    }

    /// Evaluates the expression under a concrete integer assignment.
    ///
    /// Returns `None` if any non-zero-coefficient variable is missing or if
    /// intermediate arithmetic overflows `i128`.
    pub fn eval(&self, vals: &HashMap<SmtVar, i128>) -> Option<i128> {
        let mut acc = self.constant;
        for (v, &c) in &self.terms {
            if c == 0 {
                continue;
            }
            let &x = vals.get(v)?;
            let prod = c.checked_mul(x)?;
            acc = acc.checked_add(prod)?;
        }
        Some(acc)
    }
}

/// Atomic constraint in the combined EUF + LIA + String theory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtAtom {
    /// Linear integer comparison `lhs <op> rhs`.
    LinearCmp {
        lhs: LinearExpr,
        op: CmpOp,
        rhs: i128,
    },
    /// Concrete string equality `var == literal`.
    StrEq(SmtVar, String),
    /// Concrete string disequality `var != literal`.
    StrNe(SmtVar, String),
    /// Symbolic string variable equality `a == b`.
    StrVarEq(SmtVar, SmtVar),
    /// Symbolic string variable disequality `a != b`.
    StrVarNe(SmtVar, SmtVar),
    /// String prefix constraint `var.starts_with(prefix)`.
    StrPrefix(SmtVar, String),
    /// String suffix constraint `var.ends_with(suffix)`.
    StrSuffix(SmtVar, String),
    /// String substring constraint `var.contains(needle)`.
    StrContains(SmtVar, String),
    /// String byte-length comparison `len(var) <op> rhs`, linked to LIA via `__len__<var>`.
    StrLenCmp { var: SmtVar, op: CmpOp, rhs: i128 },
    /// ASCII character-set restriction: every byte `b` of `var` must satisfy `b < 128 && allowed[b]`.
    StrCharset { var: SmtVar, allowed: [bool; 128] },
    /// Opaque boolean predicate truth assignment (EUF consistency).
    BoolPred { key: String, val: bool },
    /// Pointer/reference nullability constraint.
    IsNull { var: SmtVar, is_null: bool },
    /// Pointer/reference equality (aliasing).
    VarAlias { a: SmtVar, b: SmtVar },
    /// Pointer/reference disequality (non-aliasing).
    VarNotAlias { a: SmtVar, b: SmtVar },
}

/// Concrete satisfying assignment verified against all input [`SmtAtom`] constraints.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SmtModel {
    pub ints: HashMap<SmtVar, i128>,
    pub strs: HashMap<SmtVar, String>,
    pub bools: HashMap<String, bool>,
}

/// Result of solving a conjunction of [`SmtAtom`] constraints.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SmtResult {
    /// Satisfiable with a fully verified concrete witness model.
    Sat(SmtModel),
    /// Mathematically unsatisfiable, with a concise reason describing the contradiction.
    Unsat(String),
    /// Neither a verified witness nor a sound unsatisfiability proof could be obtained
    /// within the decidable fragment / resource budget.
    Unknown,
}
