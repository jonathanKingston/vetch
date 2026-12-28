use super::{Frame, Place, Result, State, Step, Ty, V, js, l};
use crate::scalar_core::promoted_str;

// Only nested, single-payload enum projections may move out of a
// local. Never invalidate a borrowed record by moving through a deref.
fn movable(place: &l::Place) -> bool {
    match &place.kind {
        l::PlaceKind::Local(_) => true,
        l::PlaceKind::Projection(base, l::Projection::Field(Some(_), 0)) => movable(base),
        _ => false,
    }
}

impl Frame<'_, '_> {
    pub(super) fn read(&self, p: &l::Place, env: &State) -> Result<(Place, Ty)> {
        let invalid = "invalid or uninitialized DOM place";
        let (place, ty) = match &p.kind {
            l::PlaceKind::Local(id) if env.ready.contains(id) => {
                (Place(*id, vec![]), self.ty(*id)?.clone())
            }
            l::PlaceKind::Projection(parent, op) => {
                let (mut place, ty) = self.read(parent, env)?;
                let ty = match (ty, op) {
                    (Ty::Ref(ty, _), l::Projection::Deref) => *ty,
                    (Ty::Record(id), l::Projection::Field(None, index)) => {
                        let (name, ty) = self.cx.fields(id)?.get(*index).ok_or(invalid)?.clone();
                        place.1.push(name);
                        ty
                    }
                    (ty, l::Projection::Field(Some(tag), 0))
                        if env.known.get(&place) == Some(tag) =>
                    {
                        let (key, value) = match (ty, tag) {
                            (Ty::Option(t), 1) => ("value", t),
                            (Ty::Result(t, _), 0) => ("ok", t),
                            (Ty::Result(_, t), 1) => ("err", t),
                            _ => return Err(invalid.into()),
                        };
                        place.1.push(key.into());
                        *value
                    }
                    _ => return Err("unchecked DOM projection or variant".into()),
                };
                (place, ty)
            }
            _ => return Err(invalid.into()),
        };
        if ty == Ty::Pointer || ty != self.cx.ty(p.ty.get())? {
            return Err("DOM place type mismatch".into());
        }
        Ok((place, ty))
    }

    pub(super) fn set(&self, dest: &l::Place, value: V, ty: Ty, env: &mut State) -> Result<Step> {
        let invalid = "DOM writes require an exact local or mutable state field";
        let place = match &dest.kind {
            l::PlaceKind::Local(id) if *self.ty(*id)? == ty && env.live.contains(id) => {
                env.clear(*id);
                env.ready.insert(*id);
                Place(*id, vec![])
            }
            l::PlaceKind::Projection(base, l::Projection::Field(None, _)) => {
                let (p, _) = self.read(dest, env)?;
                if p.0 != 1
                    || p.1.len() != 1
                    || self.cx.ty(base.ty.get())? != Ty::Record(self.cx.state)
                    || self.ty(1)? != &Ty::Ref(Box::new(Ty::Record(self.cx.state)), true)
                {
                    return Err(invalid.into());
                }
                p
            }
            _ => return Err(invalid.into()),
        };
        if matches!(ty, Ty::Pointer | Ty::Ref(_, true)) || ty != self.cx.ty(dest.ty.get())? {
            return Err(invalid.into());
        }
        Ok(Step::Set(place, value))
    }

    pub(super) fn operand(&self, v: &l::Operand, env: &mut State) -> Result<(V, Ty)> {
        let value = match v {
            l::Operand::Copy(p, _) | l::Operand::Move(p) => {
                let (place, ty) = self.read(p, env)?;
                match v {
                    l::Operand::Copy(..) if matches!(ty, Ty::Word | Ty::Bool | Ty::Float) => {}
                    l::Operand::Move(_) if movable(p) => env.clear(place.0),
                    _ => return Err("unsupported DOM copy or projected move".into()),
                }
                let value = match (&ty, place.1.is_empty()) {
                    (Ty::Word, false) => V::Observed(place, js::Scalar::U32),
                    (Ty::Bool, false) => V::Observed(place, js::Scalar::Bool),
                    (Ty::Float, false) => V::Observed(place, js::Scalar::F64),
                    _ => V::Read(place),
                };
                return Ok((value, ty));
            }
            l::Operand::Const(c) => match &c.get().kind {
                l::ConstantKind::Bool(b) => (V::Flag(*b), Ty::Bool),
                l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n)) if w == "U32" => (
                    V::Word(n.parse().map_err(|_| "invalid DOM u32 literal")?),
                    Ty::Word,
                ),
                l::ConstantKind::Float(f) if f.ty == "F64" => (
                    V::Float(f.bits.parse().map_err(|_| "invalid DOM f64 literal")?),
                    Ty::Float,
                ),
                _ => return Err("unsupported DOM literal".into()),
            },
            _ => return Err("unsupported DOM operand".into()),
        };
        if self.cx.ty(v.ty())? != value.1 {
            return Err("DOM literal type mismatch".into());
        }
        Ok(value)
    }

    pub(super) fn rvalue(&self, rhs: &l::Rvalue, env: &mut State) -> Result<(V, Ty)> {
        use l::{BinaryOp as B, Overflow as O};
        match rhs {
            l::Rvalue::Use(op, flag) if flag == "Yes" => self.operand(op, env),
            l::Rvalue::Ref(b) if matches!(b.kind, l::BorrowKind::Shared) => {
                let (v, ty) = if matches!(b.place.kind, l::PlaceKind::Global(_)) {
                    (
                        V::Text(promoted_str::literal(b, &self.cx.records)?.into()),
                        Ty::Str,
                    )
                } else {
                    let (p, ty) = self.read(&b.place, env)?;
                    if ty == Ty::Str {
                        promoted_str::reborrow(b)?;
                    } else if !matches!(ty, Ty::Text | Ty::Record(_)) {
                        return Err("unsupported DOM shared borrow".into());
                    }
                    (V::Read(p), ty)
                };
                Ok((v, Ty::Ref(Box::new(ty), false)))
            }
            l::Rvalue::BinaryOp(op, a, b) => {
                let (a, ta) = self.operand(a, env)?;
                let (b, tb) = self.operand(b, env)?;
                let (op, ty) = match (op, ta, tb) {
                    (B::Add(O::Panic), Ty::Word, Ty::Word) => (js::Op::CheckedAdd, Ty::Word),
                    (B::Sub(O::Wrap), Ty::Float, Ty::Float) => (js::Op::FloatSub, Ty::Float),
                    (B::Ge, Ty::Float, Ty::Float) => (js::Op::Ge, Ty::Bool),
                    (B::Eq, Ty::Word, Ty::Word) | (B::Eq, Ty::Bool, Ty::Bool) => {
                        (js::Op::Eq, Ty::Bool)
                    }
                    _ => return Err("unsupported DOM arithmetic".into()),
                };
                Ok((V::Binary(op, Box::new(a), Box::new(b)), ty))
            }
            l::Rvalue::Aggregate(l::Aggregate::Adt(a, variant, None), args) => {
                let ty = self.cx.adt(a, super::types::TYPE_DEPTH)?;
                let fields = match (&ty, variant) {
                    (Ty::Unit, None) if args.is_empty() => return Ok((V::Unit, ty)),
                    (Ty::Record(id), None) => self.cx.fields(*id)?,
                    (Ty::Option(_), Some(0)) if args.is_empty() => return Ok((V::Null, ty)),
                    (Ty::Option(t), Some(1)) => vec![("value".into(), *t.clone())],
                    (Ty::Result(t, _), Some(0)) => vec![("ok".into(), *t.clone())],
                    (Ty::Result(_, t), Some(1)) => vec![("err".into(), *t.clone())],
                    _ => return Err("invalid DOM constructor".into()),
                };
                if args.len() != fields.len() {
                    return Err("wrong number of DOM fields".into());
                }
                let values = args
                    .iter()
                    .zip(fields)
                    .map(|(v, (name, t))| {
                        let (value, received) = self.operand(v, env)?;
                        if t != received {
                            return Err("DOM constructor field type mismatch".into());
                        }
                        Ok((name, value))
                    })
                    .collect::<Result<_>>()?;
                Ok((V::Record(values), ty))
            }
            _ => Err("unsupported DOM assignment".into()),
        }
    }
}
