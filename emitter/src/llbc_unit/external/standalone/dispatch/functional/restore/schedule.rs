//! Additional functional check over the original checked LLBC graph.
//! Keep data operations, branch polarity and field captures. Storage,
//! borrow validity, drops and unwind checks still run in normal lowering.
//! Locals are bound by definition, never by a source-specific number.
use super::{MISMATCH, Result, l, require};
use crate::scalar_core::{RecordContext, owned_text::view::method::Method};
use std::collections::{BTreeSet, VecDeque};

#[derive(PartialEq, Eq)]
pub(super) enum Place {
    Payload(l::Id),
    Local(l::Id),
    Field(l::Id, usize),
    Deref(l::Id),
    Read(l::Id, usize),
}
use Place::*;

#[derive(PartialEq, Eq)]
pub(super) enum Value {
    Word(u32),
    Literal(String),
    Concat(l::Id, l::Id),
    Strip(l::Id, l::Id),
    Flag(bool),
    Take(Place),
    Absent,
    Present(l::Id),
    Apply(l::Id, l::Id),
    Positive(l::Id),
    Copy(Place),
    Move(l::Id),
    Borrow(Place),
    Reserve(Place),
    Equal(l::Id, u32),
    Different(l::Id, l::Id),
    Less(l::Id, l::Id),
    Increment(l::Id),
    Widen(l::Id),
    Enum(l::Id, u32),
    Make(l::Id, Vec<Value>),
    Call(l::Id),
    New,
    Len(l::Id),
    Index(l::Id, l::Id),
    View(l::Id),
    Trim(l::Id),
    Empty(l::Id),
    Own(l::Id),
    Push(l::Id, l::Id),
}
use Value::*;

#[derive(PartialEq, Eq)]
pub(super) enum Step {
    Store(Place, Value),
    Match(l::Id),
    If(l::Id),
    Else,
    End,
    Loop,
    Break,
    Continue,
    Drop(l::Id),
    Return,
}
use Step::*;

fn place(p: &l::Place) -> Result<Place> {
    use l::PlaceKind as K;
    match &p.kind {
        K::Local(id) => Ok(Local(*id)),
        K::Projection(base, l::Projection::Deref) => Ok(Deref(local(base)?)),
        K::Projection(base, l::Projection::Field(Some(1), 0)) => Ok(Payload(local(base)?)),
        K::Projection(base, l::Projection::Field(None, field)) => match place(base)? {
            Local(id) => Ok(Field(id, *field)),
            Deref(id) => Ok(Read(id, *field)),
            _ => Err(MISMATCH.into()),
        },
        _ => Err(MISMATCH.into()),
    }
}
fn local(p: &l::Place) -> Result<l::Id> {
    if let l::PlaceKind::Local(id) = p.kind {
        Ok(id)
    } else {
        Err(MISMATCH.into())
    }
}
fn moved(x: &l::Operand) -> Result<l::Id> {
    if let l::Operand::Move(p) = x {
        local(p)
    } else {
        Err(MISMATCH.into())
    }
}
fn operand(x: &l::Operand) -> Result<Value> {
    match x {
        l::Operand::Move(p) if matches!(p.kind, l::PlaceKind::Projection(..)) => {
            Ok(Take(place(p)?))
        }
        l::Operand::Move(p) => Ok(Move(local(p)?)),
        l::Operand::Copy(p, _) => Ok(Copy(place(p)?)),
        l::Operand::Const(c) => {
            if let l::ConstantKind::Bool(flag) = c.get().kind {
                return Ok(Flag(flag));
            }
            let l::ConstantKind::Integer(l::IntegerConstant::Unsigned(kind, n)) = &c.get().kind
            else {
                return Err(MISMATCH.into());
            };
            require(kind == "U32")?;
            Ok(Word(n.parse().map_err(|_| MISMATCH)?))
        }
        _ => Err(MISMATCH.into()),
    }
}

fn value(r: &RecordContext<'_>, x: &l::Rvalue) -> Result<Value> {
    use l::{BinaryOp as B, Rvalue as R};
    match x {
        R::Use(a, _) => operand(a),
        R::Ref(b) if matches!(b.place.kind, l::PlaceKind::Global(_)) => Ok(Literal(
            crate::scalar_core::promoted_str::literal(b, r)?.to_owned(),
        )),
        R::Ref(b) => match b.kind {
            l::BorrowKind::Shared => Ok(Borrow(place(&b.place)?)),
            l::BorrowKind::TwoPhaseMut => Ok(Reserve(place(&b.place)?)),
            _ => Err(MISMATCH.into()),
        },
        R::Aggregate(l::Aggregate::Adt(a, Some(tag), None), xs) if r.is_optional(a) => {
            match (*tag, xs.as_slice()) {
                (0, []) => Ok(Absent),
                (1, [v]) => Ok(Present(moved(v)?)),
                _ => Err(MISMATCH.into()),
            }
        }
        R::Aggregate(l::Aggregate::Adt(a, variant, None), xs) => match variant {
            None => Ok(Make(a.id, xs.iter().map(operand).collect::<Result<_>>()?)),
            Some(v) if xs.is_empty() => Ok(Enum(a.id, r.enums.constructor_tag(a, *v)?)),
            _ => Err(MISMATCH.into()),
        },
        R::UnaryOp(
            l::UnaryOp::Cast(l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(name)))),
            x,
        ) if name == "Usize" => Ok(Widen(moved(x)?)),
        R::BinaryOp(B::Ne, x, y) => Ok(Different(moved(x)?, moved(y)?)),
        R::BinaryOp(B::Lt, x, y) if matches!(x, l::Operand::Const(_)) && operand(x)? == Word(0) => {
            Ok(Positive(moved(y)?))
        }
        R::BinaryOp(B::Lt, x, y) => Ok(Less(moved(x)?, moved(y)?)),
        R::BinaryOp(B::Eq, x, k) if operand(k)? == Word(1) => Ok(Equal(moved(x)?, 1)),
        R::BinaryOp(B::Eq, x, k) if operand(k)? == Word(0) => Ok(Equal(moved(x)?, 0)),
        R::BinaryOp(B::Add(l::Overflow::Panic), x, k) if operand(k)? == Word(1) => {
            let Copy(Local(id)) = operand(x)? else {
                return Err(MISMATCH.into());
            };
            Ok(Increment(id))
        }
        _ => Err(MISMATCH.into()),
    }
}

fn invoke(r: &RecordContext<'_>, call: &l::CallStatement) -> Result<Value> {
    let v = &r.vectors;
    let s = &r.owned_text;
    let l::Function::Regular(f) = &call.call.func;
    let l::FunctionKind::Fun(id) = f.kind;
    match call.call.args.as_slice() {
        [] if v.matches_new_call(call)? => Ok(New),
        [] => Ok(Call(id)),
        [a, b] if s.is_strip_prefix(id) => Ok(Strip(moved(a)?, moved(b)?)),
        [a, b] if s.is_string_add(id) => Ok(Concat(moved(a)?, moved(b)?)),
        [a] if v.validate_len_call(call)? => Ok(Len(moved(a)?)),
        [a, b] if v.validate_wire_index(call)? => Ok(Index(moved(a)?, moved(b)?)),
        [a, b] if v.validate_push_call(call)? => Ok(Push(moved(a)?, moved(b)?)),
        [a] if s.validate_as_str_call(call, true)? => Ok(View(moved(a)?)),
        [a] if s.validate_from_str_call(call, true)? => Ok(Own(moved(a)?)),
        [a] => match s.validate_str_method(call, true)? {
            Some(Method::Trim) => Ok(Trim(moved(a)?)),
            Some(Method::IsEmpty) => Ok(Empty(moved(a)?)),
            // The restore schedule models vector length only. A string length
            // cannot stand in for either that operation or a callback.
            Some(Method::Len) => Err(MISMATCH.into()),
            None => Ok(Apply(id, moved(a)?)),
        },
        _ => Err(MISMATCH.into()),
    }
}

pub(super) struct Stream {
    steps: VecDeque<Step>,
    bound: BTreeSet<l::Id>,
}
impl Stream {
    pub(super) fn read(r: &RecordContext<'_>, d: &l::Declaration, arity: usize) -> Result<Self> {
        require(d.item_meta.attr_info.public)?;
        Self::helper(r, d, arity)
    }
    pub(super) fn helper(r: &RecordContext<'_>, d: &l::Declaration, arity: usize) -> Result<Self> {
        let l::Body::Structured(b) =
            serde_json::from_value(d.body.clone()).map_err(|_| MISMATCH)?
        else {
            return Err(MISMATCH.into());
        };
        require(b.locals.arg_count == arity && d.item_meta.opacity == "Transparent")?;
        let mut stream = Self {
            steps: VecDeque::new(),
            bound: (0..=arity).collect(),
        };
        stream.block(r, &b.body)?;
        Ok(stream)
    }
    fn block(&mut self, r: &RecordContext<'_>, b: &l::Block) -> Result<()> {
        use l::StatementKind as S;
        for s in &b.statements {
            let step = match &s.kind {
                S::StorageLive(_) | S::StorageDead(_) | S::Borrowck(l::Borrowck::FakeRead(_)) => {
                    continue;
                }
                S::Assign(dst, x) => Store(place(dst)?, value(r, x)?),
                S::Call(c) => Store(Local(local(&c.dest)?), invoke(r, c)?),
                S::Drop { place, .. } => Drop(local(place)?),
                S::Loop(body) => {
                    self.steps.push_back(Loop);
                    self.block(r, body)?;
                    End
                }
                S::Break(0) => Break,
                S::Continue(0) => Continue,
                S::Return => Return,
                S::Switch(s) if matches!(s.data.scrutinee, l::Scrutinee::Discriminant(_)) => {
                    let l::Scrutinee::Discriminant(p) = &s.data.scrutinee else {
                        return Err(MISMATCH.into());
                    };
                    let l::Type::Adt(a) = p.ty.get() else {
                        return Err(MISMATCH.into());
                    };
                    require(r.is_optional(a))?;
                    let (none, some) = crate::scalar_core::optional_records::optional_arms(s, a)?;
                    self.steps.push_back(Match(local(p)?));
                    self.block(r, &s.branches[none])?;
                    self.steps.push_back(Else);
                    self.block(r, &s.branches[some])?;
                    End
                }
                S::Switch(s) => {
                    let l::Scrutinee::Value(x) = &s.data.scrutinee else {
                        return Err(MISMATCH.into());
                    };
                    let [(pattern, 1)] = s.data.branches.as_slice() else {
                        return Err(MISMATCH.into());
                    };
                    let [yes, no] = s.branches.as_slice() else {
                        return Err(MISMATCH.into());
                    };
                    require(
                        matches!(pattern.get().kind, l::ConstantKind::Bool(false))
                            && s.data.fallback == Some(0),
                    )?;
                    self.steps.push_back(If(moved(x)?));
                    self.block(r, yes)?;
                    self.steps.push_back(Else);
                    self.block(r, no)?;
                    End
                }
                _ => return Err(MISMATCH.into()),
            };
            self.steps.push_back(step);
        }
        Ok(())
    }
    pub(super) fn apply(&mut self, argument: l::Id) -> Result<(l::Id, l::Id)> {
        let Some(Store(Local(id), Apply(target, value))) = self.steps.pop_front() else {
            return Err(MISMATCH.into());
        };
        require(argument == value && self.bound.insert(id))?;
        Ok((target, id))
    }
    pub(super) fn fresh(&mut self, expected: Value) -> Result<l::Id> {
        let Some(Store(Local(id), actual)) = self.steps.pop_front() else {
            return Err(MISMATCH.into());
        };
        require(actual == expected && self.bound.insert(id))?;
        Ok(id)
    }
    pub(super) fn take<const N: usize>(&mut self, expected: [Step; N]) -> Result<()> {
        require(
            expected
                .into_iter()
                .all(|step| self.steps.pop_front() == Some(step)),
        )
    }
    pub(super) fn finish(self) -> Result<()> {
        require(self.steps.is_empty())
    }
}
