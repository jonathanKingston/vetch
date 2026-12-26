//! Closed procedures with private aggregates and lexically nested control.
//! Source names do not select operations. Only scalar and fixed-buffer
//! boundaries can cross into this representation. Closures have static targets.
use std::collections::{BTreeMap, BTreeSet};

pub type Id = usize;
type Check<T = ()> = Result<T, String>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Scalar {
    U8,
    U32,
    U64,
    Usize,
    I32,
    F64,
    Bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Layout {
    Struct(Id),
    Enum(Id),
    Tuple,
    Option,
    Result,
    Control,
    Range,
    Inclusive,
    Iterator,
    MutIterator,
    Reverse,
    Enumerate,
    Zip,
    Chunks,
    SliceError,
    Never,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Type {
    Number(Scalar),
    Product(Layout, Vec<Type>),
    Ref { mutable: bool, to: Box<Type> },
    Array(Box<Type>, u32),
    Slice(Box<Type>),
}

impl Type {
    pub fn scalar(&self) -> Check<Scalar> {
        match self {
            Self::Number(x) => Ok(*x),
            _ => Err(format!("expected a scalar, received {self:?}")),
        }
    }
    pub fn fields<'a>(&'a self, layouts: &'a Layouts, variant: Option<usize>) -> Check<&'a [Type]> {
        let Type::Product(shape, args) = self else {
            return Err(format!("expected product, got {self:?}"));
        };
        let fields = match (shape, variant) {
            (Layout::Struct(id), None) => {
                layouts.get(id).and_then(|l| l.first()).map(Vec::as_slice)
            }
            (Layout::Enum(id), Some(v)) => {
                layouts.get(id).and_then(|l| l.get(v)).map(Vec::as_slice)
            }
            (Layout::Tuple, None) => Some(args.as_slice()),
            (Layout::Option, Some(0)) => Some(&[][..]),
            (Layout::Option, Some(1)) => args.get(..1),
            (Layout::Result, Some(i @ 0..=1)) => args.get(i..=i),
            (Layout::Control, Some(i @ 0..=1)) => args.get(1 - i..=1 - i),
            _ => None,
        };
        fields.ok_or_else(|| format!("invalid product layout {self:?} variant {variant:?}"))
    }
    pub fn unit() -> Self {
        Self::Product(Layout::Tuple, vec![])
    }
    pub fn element(&self) -> Check<&Type> {
        match self {
            Self::Array(t, _) | Self::Slice(t) => Ok(t),
            _ => Err("expected array or slice".into()),
        }
    }
    pub fn target(&self, write: bool) -> Check<&Type> {
        match self {
            Self::Ref { mutable, to } if !write || *mutable => Ok(to),
            _ => Err("invalid reference access".into()),
        }
    }
}

#[derive(Debug, Clone)]
pub enum Place {
    Local(Id),
    Deref(Box<Place>),
    Field(Box<Place>, Option<usize>, usize),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Literal {
    Integer(Scalar, i128),
    FloatBits(u64),
    Bool(bool),
}

#[derive(Debug, Clone)]
pub enum Operand {
    Literal(Literal),
    Load(Place),
    Copy(Place),
    Constant(Id),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Binary {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Overflow {
    Panic,
    Wrap,
    Option,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Combinator {
    Map,
    MapOr,
    SomeAnd,
    NoneOr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Builtin {
    UnwrapOption,
    OptionDefault,
    ResultDefault,
    UnwrapResult,
    BranchResult,
    Residual,
    Apply(Combinator, Id),
    RangeInclusive,
    Reverse,
    Enumerate,
    Next,
    Identity,
    Items,
    Chunks,
    Zip,
    Index,
    Repeat(u32),
    IntoArray(u32),
    RotateRight,
    FromBigEndian,
}

#[derive(Debug, Clone)]
pub enum Expression {
    Use(Operand),
    Borrow { source: Place, mutable: bool },
    Binary(Scalar, Binary, Overflow, Operand, Operand),
    Neg(Scalar, Operand),
    Not(Scalar, Operand),
    Cast(Scalar, Scalar, Operand),
    Array(Vec<Operand>),
    Product(Option<usize>, Vec<Operand>),
    Call(Id, Vec<Operand>),
    Builtin(Builtin, Vec<Operand>),
}

#[derive(Debug)]
pub enum Step {
    Clear(Id),
    Set(Place, Expression),
    Switch {
        test: Operand,
        discriminant: bool,
        cases: Vec<(Literal, usize)>,
        fallback: Option<usize>,
        arms: Vec<Vec<Step>>,
    },
    Loop(Vec<Step>),
    Continue(usize),
    Break(usize),
    Return,
}

#[derive(Debug)]
pub struct Function {
    pub args: usize,
    pub locals: Vec<Type>,
    pub body: Vec<Step>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Input {
    Scalar(Scalar),
    Fixed {
        byte: bool,
        length: u32,
        mutable: bool,
    },
    Blocks {
        length: u32,
    },
}

#[derive(Debug)]
pub struct Export {
    pub id: Id,
    pub name: String,
    pub inputs: Vec<Input>,
    pub result: Option<Scalar>,
}

/// Field types for each local struct or enum variant, in declaration order.
pub type Layouts = BTreeMap<Id, Vec<Vec<Type>>>;

#[derive(Debug)]
pub struct Checked {
    functions: BTreeMap<Id, Function>,
    exports: Vec<Export>,
    layouts: Layouts,
}

impl Literal {
    fn kind(self) -> Check<Type> {
        let t = match self {
            Self::FloatBits(_) => Scalar::F64,
            Self::Bool(_) => Scalar::Bool,
            Self::Integer(t, n) => {
                let fits = match t {
                    Scalar::U8 => u8::try_from(n).is_ok(),
                    Scalar::U32 => u32::try_from(n).is_ok(),
                    Scalar::U64 => u64::try_from(n).is_ok(),
                    Scalar::Usize => u64::try_from(n).is_ok(),
                    Scalar::I32 => i32::try_from(n).is_ok(),
                    _ => false,
                };
                if !fits {
                    return Err("procedure integer out of range".into());
                }
                t
            }
        };
        Ok(Type::Number(t))
    }
}

fn require(test: bool, message: &str) -> Check {
    if test { Ok(()) } else { Err(message.into()) }
}

fn input(ty: &Type, buffers: bool) -> Check<Input> {
    if let Type::Number(t) = ty
        && *t != Scalar::Usize
    {
        return Ok(Input::Scalar(*t));
    }
    if buffers && let Type::Ref { mutable, to } = ty {
        match &**to {
            Type::Array(t, n) if matches!(**t, Type::Number(Scalar::U8 | Scalar::U32)) => {
                return Ok(Input::Fixed {
                    byte: **t == Type::Number(Scalar::U8),
                    length: *n,
                    mutable: *mutable,
                });
            }
            Type::Slice(t) if !mutable => {
                if let Type::Array(item, n) = &**t
                    && **item == Type::Number(Scalar::U8)
                {
                    return Ok(Input::Blocks { length: *n });
                }
            }
            _ => {}
        }
    }
    Err("procedure export needs scalars or explicitly selected fixed arrays".into())
}

impl Checked {
    pub fn functions(&self) -> &BTreeMap<Id, Function> {
        &self.functions
    }
    pub fn exports(&self) -> &[Export] {
        &self.exports
    }
    pub fn new(
        functions: BTreeMap<Id, Function>,
        layouts: Layouts,
        exports: Vec<(Id, String)>,
        buffers: bool,
    ) -> Check<Self> {
        let mut unit = Self {
            functions,
            layouts,
            exports: vec![],
        };
        require(
            !exports.is_empty() && unit.functions.len() <= 512,
            "invalid procedure set",
        )?;
        for t in unit.layouts.values().flatten().flatten() {
            unit.check_type(t)?;
        }
        for f in unit.functions.values() {
            require(
                f.locals.len() > f.args && f.locals.len() <= 16384 && f.args <= 128,
                "invalid procedure locals",
            )?;
            for t in &f.locals {
                unit.check_type(t)?;
            }
        }
        let mut names = BTreeSet::new();
        for (id, name) in exports {
            let f = unit.function(id)?;
            let inputs = f.locals[1..=f.args]
                .iter()
                .map(|t| input(t, buffers))
                .collect::<Check<Vec<_>>>()?;
            let result = if f.locals[0] == Type::unit() {
                None
            } else {
                Some(f.locals[0].scalar()?)
            };
            require(
                result != Some(Scalar::Usize) && name != "then" && names.insert(name.clone()),
                "invalid procedure export",
            )?;
            unit.exports.push(Export {
                id,
                name,
                inputs,
                result,
            });
        }
        for (id, f) in &unit.functions {
            unit.check_steps(f, &f.body, 0)
                .and_then(|()| flow::verify(f))
                .map_err(|e| format!("procedure {id}: {e}"))?;
        }
        Ok(unit)
    }
    fn function(&self, id: Id) -> Check<&Function> {
        self.functions
            .get(&id)
            .ok_or_else(|| format!("missing procedure {id}"))
    }
    fn place<'a>(&'a self, f: &'a Function, p: &Place, write: bool) -> Check<&'a Type> {
        match p {
            Place::Local(i) => f.locals.get(*i).ok_or_else(|| "missing local".into()),
            Place::Deref(p) => self.place(f, p, false)?.target(write),
            Place::Field(p, v, i) => self
                .place(f, p, write)?
                .fields(&self.layouts, *v)?
                .get(*i)
                .ok_or_else(|| "unknown field".into()),
        }
    }
    fn operand(&self, f: &Function, v: &Operand) -> Check<Type> {
        Ok(match v {
            Operand::Literal(l) => l.kind()?,
            Operand::Load(p) => self.place(f, p, false)?.clone(),
            Operand::Copy(p) => {
                let t = self.place(f, p, false)?;
                require(
                    matches!(
                        t,
                        Type::Array(..)
                            | Type::Product(
                                Layout::Tuple
                                    | Layout::Struct(_)
                                    | Layout::Enum(_)
                                    | Layout::Option
                                    | Layout::Result,
                                _
                            )
                    ),
                    "expected copyable aggregate",
                )?;
                t.clone()
            }
            Operand::Constant(id) => {
                let c = self.function(*id)?;
                require(
                    c.args == 0 && matches!(c.locals[0], Type::Array(..)),
                    "invalid constant initializer",
                )?;
                c.locals[0].clone()
            }
        })
    }
    fn expression(&self, f: &Function, dest: &Type, e: &Expression) -> Check {
        use Expression::*;
        let get = |v: &Operand| self.operand(f, v);
        let args = |vs: &[Operand]| vs.iter().map(get).collect::<Check<Vec<_>>>();
        let result = match e {
            Use(v) => get(v)?,
            Borrow { source, mutable } => Type::Ref {
                mutable: *mutable,
                to: Box::new(self.place(f, source, *mutable)?.clone()),
            },
            Binary(t, op, overflow, a, b) => {
                let left = get(a)?.scalar()?;
                let right = get(b)?.scalar()?;
                require(
                    *t == left && left.binary(*op, *overflow, right),
                    "invalid binary operands",
                )?;
                match op {
                    self::Binary::Eq
                    | self::Binary::Ne
                    | self::Binary::Lt
                    | self::Binary::Le
                    | self::Binary::Gt
                    | self::Binary::Ge => Type::Number(Scalar::Bool),
                    _ if *overflow == Overflow::Option => {
                        Type::Product(Layout::Option, vec![Type::Number(*t)])
                    }
                    _ => Type::Number(*t),
                }
            }
            Neg(t, x) | Not(t, x) => {
                require(
                    get(x)?.scalar()? == *t
                        && matches!(
                            e,
                            Neg(Scalar::I32 | Scalar::F64, _)
                                | Not(Scalar::I32 | Scalar::U32 | Scalar::Bool, _)
                        ),
                    "invalid unary operand",
                )?;
                Type::Number(*t)
            }
            Cast(from, to, x) => {
                require(
                    get(x)?.scalar()? == *from
                        && *to != Scalar::Bool
                        && !(*from == Scalar::Bool && *to == Scalar::F64),
                    "invalid cast operand",
                )?;
                Type::Number(*to)
            }
            Array(vs) => {
                let Type::Array(t, n) = dest else {
                    return Err("expected array".into());
                };
                require(
                    vs.len() == *n as usize && args(vs)?.iter().all(|v| v == &**t),
                    "invalid array members",
                )?;
                dest.clone()
            }
            Product(variant, vs) => {
                let types = args(vs)?;
                if let Type::Product(Layout::Range, params) = dest {
                    require(
                        variant.is_none()
                            && params.len() == 1
                            && types.len() == 2
                            && types.iter().all(|t| t == &params[0]),
                        "invalid range",
                    )?;
                } else {
                    let fields = dest.fields(&self.layouts, *variant)?;
                    if fields != types {
                        return Err(format!(
                            "invalid product fields {types:?} expected {fields:?}"
                        ));
                    }
                }
                dest.clone()
            }
            Call(id, vs) => {
                let callee = self.function(*id)?;
                let actual = args(vs)?;
                if callee.locals[1..=callee.args] != actual {
                    return Err(format!(
                        "invalid arguments to {id}: {actual:?} expected {:?}",
                        &callee.locals[1..=callee.args]
                    ));
                }
                callee.locals[0].clone()
            }
            Builtin(op, vs) => {
                self.builtin(*op, &args(vs)?, dest)?;
                dest.clone()
            }
        };
        if dest != &result {
            return Err(format!("expected {dest:?}, got {result:?}"));
        }
        Ok(())
    }
    fn check_steps(&self, f: &Function, body: &[Step], depth: usize) -> Check {
        for step in body {
            match step {
                Step::Clear(i) => require(*i < f.locals.len(), "missing local")?,
                Step::Set(place, op) => self.expression(f, self.place(f, place, true)?, op)?,
                Step::Switch {
                    test,
                    discriminant,
                    cases,
                    fallback,
                    arms,
                } => {
                    let ty = self.operand(f, test)?;
                    let count = match (&ty, *discriminant) {
                        (Type::Product(Layout::Enum(id), _), true) => self.layouts[id].len(),
                        (
                            Type::Product(Layout::Option | Layout::Control | Layout::Result, _),
                            true,
                        ) => 2,
                        (Type::Number(Scalar::Bool), false) => 2,
                        (Type::Number(Scalar::U8), false) => 256,
                        (
                            Type::Number(Scalar::U32 | Scalar::Usize | Scalar::U64 | Scalar::I32),
                            false,
                        ) => usize::MAX,
                        _ => return Err("invalid discriminant".into()),
                    };
                    let mut values = Vec::new();
                    for (v, i) in cases {
                        require(
                            *i < arms.len()
                                && !values.contains(v)
                                && (if *discriminant {
                                    matches!(v,Literal::Integer(Scalar::U32,n) if *n>=0 && *n<count as i128)
                                } else {
                                    v.kind()? == ty
                                }),
                            "invalid switch arm",
                        )?;
                        values.push(*v);
                    }
                    require(
                        fallback.map_or(cases.len() == count, |i| i < arms.len()),
                        "invalid fallback",
                    )?;
                    for arm in arms {
                        self.check_steps(f, arm, depth)?;
                    }
                }
                Step::Loop(steps) => self.check_steps(f, steps, depth + 1)?,
                Step::Break(n) | Step::Continue(n) => require(*n < depth, "invalid loop jump")?,
                Step::Return => {}
            }
        }
        Ok(())
    }
}
mod builtins;
mod flow;
mod types;
