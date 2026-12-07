//! Unified polyglot High-Level Intermediate Representation (HIR).
//!
//! Pure syntax-level representation lowered from Ironoak CSTs.

/// Half-open UTF-8 byte span `[start, end)` in the source file.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl Span {
    #[inline]
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }

    #[inline]
    pub const fn merge(self, other: Self) -> Self {
        let start = if self.start <= other.start {
            self.start
        } else {
            other.start
        };
        let end = if self.end >= other.end {
            self.end
        } else {
            other.end
        };
        Self { start, end }
    }

    #[inline]
    pub const fn len(self) -> u32 {
        self.end.saturating_sub(self.start)
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

/// Top-level lowered representation of a single source file.
#[derive(Clone, Debug, PartialEq)]
pub struct HirFile {
    pub language: &'static str,
    pub imports: Vec<HirImport>,
    pub classes: Vec<HirClass>,
    pub functions: Vec<HirFn>,
    pub top_stmts: Vec<HirStmt>,
    pub consts: Vec<(String, HirLiteral)>,
}

impl HirFile {
    pub fn new(language: &'static str) -> Self {
        Self {
            language,
            imports: Vec::new(),
            classes: Vec::new(),
            functions: Vec::new(),
            top_stmts: Vec::new(),
            consts: Vec::new(),
        }
    }
}

/// Import / include / use / require directive.
#[derive(Clone, Debug, PartialEq)]
pub struct HirImport {
    pub module: String,
    pub names: Vec<(String, Option<String>)>,
    pub span: Span,
}

/// Class, struct, interface, trait, record, or module type declaration.
#[derive(Clone, Debug, PartialEq)]
pub struct HirClass {
    pub name: String,
    pub bases: Vec<String>,
    pub annotations: Vec<String>,
    pub fields: Vec<HirField>,
    pub methods: Vec<HirFn>,
    pub span: Span,
}

/// Field or property member on a class/struct.
#[derive(Clone, Debug, PartialEq)]
pub struct HirField {
    pub name: String,
    pub ty: Option<String>,
    pub init: Option<HirExpr>,
    pub is_const: bool,
    pub span: Span,
}

/// Function, method, or closure parameter.
#[derive(Clone, Debug, PartialEq)]
pub struct HirParam {
    pub name: String,
    pub ty: Option<String>,
    pub annotations: Vec<String>,
    pub default: Option<HirExpr>,
    pub span: Span,
}

/// Function, method, constructor, or local function definition.
#[derive(Clone, Debug, PartialEq)]
pub struct HirFn {
    pub name: String,
    pub class_name: Option<String>,
    pub params: Vec<HirParam>,
    pub return_ty: Option<String>,
    pub annotations: Vec<String>,
    pub is_method: bool,
    pub is_constructor: bool,
    pub is_async: bool,
    pub is_test: bool,
    pub body: Vec<HirStmt>,
    pub span: Span,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    ModAssign,
    ConcatAssign,
    BitOrAssign,
    BitAndAssign,
    NullCoalesceAssign,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
    Plus,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Concat,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    In,
    NotIn,
    Is,
    IsNot,
    RegexMatch,
    RegexNotMatch,
    NullCoalesce,
    Pipeline,
}

/// L-value / binding target in declarations and assignments.
#[derive(Clone, Debug, PartialEq)]
pub enum HirTarget {
    Ident(String),
    Field {
        base: Box<HirExpr>,
        field: String,
    },
    Index {
        base: Box<HirExpr>,
        index: Box<HirExpr>,
    },
    Destructure(Vec<HirTarget>),
    Wildcard,
}

/// Single arm of a `switch` / `match` / `case` / `when` statement.
#[derive(Clone, Debug, PartialEq)]
pub struct HirSwitchArm {
    pub patterns: Vec<HirExpr>,
    pub body: Vec<HirStmt>,
    pub falls_through: bool,
    pub span: Span,
}

/// Exception handler clause inside a `try` statement.
#[derive(Clone, Debug, PartialEq)]
pub struct HirCatch {
    pub var_name: Option<String>,
    pub ty: Option<String>,
    pub body: Vec<HirStmt>,
    pub span: Span,
}

/// Statement node in the unified HIR.
#[derive(Clone, Debug, PartialEq)]
pub enum HirStmt {
    VarDecl {
        target: HirTarget,
        ty: Option<String>,
        init: Option<HirExpr>,
        is_const: bool,
        span: Span,
    },
    Assign {
        target: HirTarget,
        op: AssignOp,
        value: HirExpr,
        span: Span,
    },
    Expr {
        expr: HirExpr,
        span: Span,
    },
    If {
        cond: HirExpr,
        then_body: Vec<HirStmt>,
        else_body: Vec<HirStmt>,
        span: Span,
    },
    Switch {
        scrutinee: HirExpr,
        arms: Vec<HirSwitchArm>,
        default: Vec<HirStmt>,
        span: Span,
    },
    Loop {
        init: Option<Box<HirStmt>>,
        cond: Option<HirExpr>,
        update: Option<Box<HirStmt>>,
        iter_var: Option<HirTarget>,
        iter_expr: Option<HirExpr>,
        body: Vec<HirStmt>,
        is_do_while: bool,
        span: Span,
    },
    Try {
        body: Vec<HirStmt>,
        catches: Vec<HirCatch>,
        finally: Vec<HirStmt>,
        span: Span,
    },
    Return {
        value: Option<HirExpr>,
        span: Span,
    },
    Throw {
        value: Option<HirExpr>,
        span: Span,
    },
    Break {
        label: Option<String>,
        span: Span,
    },
    Continue {
        label: Option<String>,
        span: Span,
    },
    Block {
        stmts: Vec<HirStmt>,
        span: Span,
    },
    LocalFn(HirFn),
}

impl HirStmt {
    pub fn span(&self) -> Span {
        match self {
            Self::VarDecl { span, .. }
            | Self::Assign { span, .. }
            | Self::Expr { span, .. }
            | Self::If { span, .. }
            | Self::Switch { span, .. }
            | Self::Loop { span, .. }
            | Self::Try { span, .. }
            | Self::Return { span, .. }
            | Self::Throw { span, .. }
            | Self::Break { span, .. }
            | Self::Continue { span, .. }
            | Self::Block { span, .. } => *span,
            Self::LocalFn(f) => f.span,
        }
    }
}

/// Single argument in a call expression.
#[derive(Clone, Debug, PartialEq)]
pub struct HirArg {
    pub name: Option<String>,
    pub value: HirExpr,
    pub is_spread: bool,
}

/// Piece of an interpolated string / template literal.
#[derive(Clone, Debug, PartialEq)]
pub enum HirTemplatePart {
    Literal(String),
    Expr(HirExpr),
}

/// Constant literal value.
#[derive(Clone, Debug, PartialEq)]
pub enum HirLiteral {
    Int(i64),
    Float(f64),
    Bool(bool),
    Null,
    Str(String),
    Regex { pattern: String, flags: String },
}

/// Expression node in the unified HIR.
#[derive(Clone, Debug, PartialEq)]
pub enum HirExpr {
    Lit {
        value: HirLiteral,
        span: Span,
    },
    Ident {
        name: String,
        span: Span,
    },
    Field {
        base: Box<HirExpr>,
        field: String,
        optional: bool,
        span: Span,
    },
    Index {
        base: Box<HirExpr>,
        index: Box<HirExpr>,
        optional: bool,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        operand: Box<HirExpr>,
        span: Span,
    },
    Binary {
        op: BinOp,
        left: Box<HirExpr>,
        right: Box<HirExpr>,
        span: Span,
    },
    Ternary {
        cond: Box<HirExpr>,
        then_expr: Box<HirExpr>,
        else_expr: Box<HirExpr>,
        span: Span,
    },
    Call {
        callee: Box<HirExpr>,
        args: Vec<HirArg>,
        is_new: bool,
        optional: bool,
        span: Span,
    },
    Template {
        parts: Vec<HirTemplatePart>,
        span: Span,
    },
    List {
        elements: Vec<HirExpr>,
        span: Span,
    },
    Map {
        entries: Vec<(Option<HirExpr>, HirExpr)>,
        span: Span,
    },
    Closure {
        params: Vec<HirParam>,
        body: Vec<HirStmt>,
        is_async: bool,
        span: Span,
    },
    Cast {
        expr: Box<HirExpr>,
        ty: String,
        span: Span,
    },
    AddressOf {
        expr: Box<HirExpr>,
        span: Span,
    },
    Deref {
        expr: Box<HirExpr>,
        span: Span,
    },
    AssignExpr {
        target: HirTarget,
        op: AssignOp,
        value: Box<HirExpr>,
        span: Span,
    },
    Raw {
        text: String,
        span: Span,
    },
}

impl HirExpr {
    pub fn span(&self) -> Span {
        match self {
            Self::Lit { span, .. }
            | Self::Ident { span, .. }
            | Self::Field { span, .. }
            | Self::Index { span, .. }
            | Self::Unary { span, .. }
            | Self::Binary { span, .. }
            | Self::Ternary { span, .. }
            | Self::Call { span, .. }
            | Self::Template { span, .. }
            | Self::List { span, .. }
            | Self::Map { span, .. }
            | Self::Closure { span, .. }
            | Self::Cast { span, .. }
            | Self::AddressOf { span, .. }
            | Self::Deref { span, .. }
            | Self::AssignExpr { span, .. }
            | Self::Raw { span, .. } => *span,
        }
    }
}
