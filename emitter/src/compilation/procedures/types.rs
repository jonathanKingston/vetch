use super::*;

pub(super) fn scalar(t: &l::Type) -> Result<Scalar> {
    use l::{IntegerType::*, Scalar::Integer, Type::Scalar as S};
    Ok(match t {
        S(l::Scalar::Bool) => Scalar::Bool,
        S(l::Scalar::Float(x)) if x == "F64" => Scalar::F64,
        S(Integer(Unsigned(x))) if x == "U8" => Scalar::U8,
        S(Integer(Unsigned(x))) if x == "U32" => Scalar::U32,
        S(Integer(Unsigned(x))) if x == "U64" => Scalar::U64,
        S(Integer(Unsigned(x))) if x == "Usize" => Scalar::Usize,
        S(Integer(Signed(x))) if x == "I32" => Scalar::I32,
        _ => return Err("unsupported procedure scalar".into()),
    })
}

pub(super) fn literal(c: &l::Constant) -> Result<Literal> {
    let t = scalar(c.ty.get())?;
    let bad = "invalid procedure constant";
    Ok(match &c.kind {
        l::ConstantKind::Float(f) if t == Scalar::F64 && f.ty == "F64" => {
            Literal::FloatBits(f.bits.parse().map_err(|_| bad)?)
        }
        l::ConstantKind::Bool(b) if t == Scalar::Bool => Literal::Bool(*b),
        l::ConstantKind::Integer(l::IntegerConstant::Signed(w, n))
            if t == Scalar::I32 && w == "I32" =>
        {
            Literal::Integer(t, n.parse().map_err(|_| bad)?)
        }
        l::ConstantKind::Integer(l::IntegerConstant::Unsigned(w, n)) if c.ty.get().unsigned(w) => {
            Literal::Integer(t, n.parse().map_err(|_| bad)?)
        }
        _ => return Err(bad.into()),
    })
}

pub(super) fn binary(op: &l::BinaryOp, t: Scalar) -> Result<(Binary, Overflow)> {
    use l::BinaryOp::*;
    let mode = |o: &l::Overflow| match (t, o) {
        (Scalar::F64, l::Overflow::Wrap | l::Overflow::Ub) => Ok(Overflow::Wrap),
        (Scalar::F64, _) | (Scalar::Bool, _) => Err("invalid numeric type"),
        (_, l::Overflow::Panic) => Ok(Overflow::Panic),
        _ => Err("expected checked arithmetic"),
    };
    Ok(match op {
        Add(o) => (Binary::Add, mode(o)?),
        Sub(o) => (Binary::Sub, mode(o)?),
        Mul(o) => (Binary::Mul, mode(o)?),
        Div(o) => (Binary::Div, mode(o)?),
        Rem(o) => (Binary::Rem, mode(o)?),
        Shl(o) => (Binary::Shl, mode(o)?),
        Shr(o) => (Binary::Shr, mode(o)?),
        Eq => (Binary::Eq, Overflow::Panic),
        Ne => (Binary::Ne, Overflow::Panic),
        Lt => (Binary::Lt, Overflow::Panic),
        Le => (Binary::Le, Overflow::Panic),
        Gt => (Binary::Gt, Overflow::Panic),
        Ge => (Binary::Ge, Overflow::Panic),
        BitAnd => (Binary::And, Overflow::Wrap),
        BitOr => (Binary::Or, Overflow::Wrap),
        BitXor => (Binary::Xor, Overflow::Wrap),
    })
}

impl Lower<'_> {
    pub(super) fn adt(&mut self, a: &l::Adt) -> Result<Type> {
        let k = match a.builtin.as_deref() {
            Some("Tuple") => Layout::Tuple,
            None => {
                let decl = self
                    .t
                    .type_decls
                    .get(a.id)
                    .and_then(Option::as_ref)
                    .filter(|d| d.def_id == a.id && d.item_meta.has_errors == Some(false))
                    .ok_or("missing procedure type")?;
                self.product(a.id, decl)?
            }
            _ => return Err(format!("unsupported builtin layout {:?}", a.builtin)),
        };
        let args = a
            .generics
            .get("types")
            .ok_or("missing type arguments")?
            .iter()
            .map(|v| {
                if v["Untagged"] == "Never" {
                    return Ok(Type::Product(Layout::Never, vec![]));
                }
                let t: l::Untagged<l::Type> = decode(v)?;
                self.ty(t.get())
            })
            .collect::<Result<_>>()?;
        Ok(Type::Product(k, args))
    }
    /// The type on each projection must match the typed slot or field it
    /// names. In particular it must not change an array copy into a move.
    pub(super) fn place(&mut self, p: &l::Place) -> Result<Place> {
        let expected = self.ty(p.ty.get())?;
        let (place, found) = match &p.kind {
            l::PlaceKind::Local(id) => (
                Place::Local(*id),
                self.locals.get(*id).ok_or("invalid local index")?.clone(),
            ),
            l::PlaceKind::Projection(base, projection) => {
                let source = Box::new(self.place(base)?);
                let ty = self.ty(base.ty.get())?;
                match projection {
                    l::Projection::Deref => (Place::Deref(source), ty.target(false)?.clone()),
                    l::Projection::Field(v, i) => (
                        Place::Field(source, *v, *i),
                        ty.fields(&self.layouts, *v)?
                            .get(*i)
                            .ok_or("invalid field index")?
                            .clone(),
                    ),
                    _ => return Err("unsupported procedure projection".into()),
                }
            }
            _ => return Err("unexpected global access".into()),
        };
        if expected != found {
            return Err("inconsistent procedure place type".into());
        }
        Ok(place)
    }
    pub(super) fn types(&mut self, ts: &[l::Untagged<l::Type>]) -> Result<Vec<Type>> {
        ts.iter().map(|v| self.ty(v.get())).collect()
    }
    fn fields(&mut self, fields: &Json) -> Result<Vec<Type>> {
        fields
            .as_array()
            .ok_or("expected product fields")?
            .iter()
            .map(|f| {
                let ty: l::Untagged<l::Type> = decode(&f["ty"])?;
                self.ty(ty.get())
            })
            .collect()
    }
    fn product(&mut self, id: Id, decl: &l::TypeDeclaration) -> Result<Layout> {
        if decl.item_meta.is_local {
            if !self.layouts.contains_key(&id) {
                // Reserve the identity before reading field types. Products
                // are private and their positions never become JS keys.
                self.layouts.insert(id, vec![]);
                let mut variants = vec![];
                if let Some(fields) = decl.kind.get("Struct") {
                    variants.push(self.fields(fields)?);
                } else if let Some(arms) = decl.kind["Enum"].as_array() {
                    for (i, arm) in arms.iter().enumerate() {
                        if arm["id"] != i
                            || arm["discriminant"]["Signed"][0] != "Isize"
                            || arm["discriminant"]["Signed"][1].as_str()
                                != Some(i.to_string().as_str())
                        {
                            return Err("expected ordinal private enum".into());
                        }
                        variants.push(self.fields(&arm["fields"])?);
                    }
                } else {
                    return Err("unsupported private procedure layout".into());
                }
                self.layouts.insert(id, variants);
            }
            return Ok(if decl.kind.get("Struct").is_some() {
                Layout::Struct(id)
            } else {
                Layout::Enum(id)
            });
        }
        let name = path(&decl.item_meta);
        Ok(match name.as_str() {
            "core::option::Option" if decl.item_meta.lang_item.as_deref() == Some("Option") => {
                Layout::Option
            }
            "core::result::Result" => Layout::Result,
            "core::ops::control_flow::ControlFlow" => Layout::Control,
            "core::ops::range::Range" => Layout::Range,
            "core::ops::range::RangeInclusive" => Layout::Inclusive,
            "core::slice::iter::Iter" => Layout::Iterator,
            "core::slice::iter::IterMut" => Layout::MutIterator,
            "core::slice::iter::ChunksExact" => Layout::Chunks,
            "core::iter::adapters::rev::Rev" => Layout::Reverse,
            "core::iter::adapters::enumerate::Enumerate" => Layout::Enumerate,
            "core::iter::adapters::zip::Zip" => Layout::Zip,
            "core::array::TryFromSliceError" => Layout::SliceError,
            _ => return Err(format!("unsupported procedure layout {name}")),
        })
    }
    pub(super) fn ty(&mut self, t: &l::Type) -> Result<Type> {
        Ok(match t {
            l::Type::Scalar(_) => Type::Number(scalar(t)?),
            l::Type::Ref(_, elem, m) => Type::Ref {
                mutable: *m == l::Mutability::Mut,
                to: Box::new(self.ty(elem.get())?),
            },
            l::Type::Slice(elem, None) => Type::Slice(Box::new(self.ty(elem.get())?)),
            l::Type::Array(elem, n, None) => {
                let size: l::Untagged<l::Constant> = decode(n)?;
                let Literal::Integer(Scalar::Usize, n @ 0..=65536) = literal(size.get())? else {
                    return Err("invalid fixed array length".into());
                };
                Type::Array(Box::new(self.ty(elem.get())?), n as u32)
            }
            l::Type::Adt(a) => self.adt(a)?,
            _ => return Err("unsupported procedure type".into()),
        })
    }
    pub(super) fn closure_method(&self, d: &l::Declaration) -> bool {
        let receiver = &d.src["TraitImpl"]["trait_ref"]["generics"]["types"][0];
        flag(&receiver["Untagged"]["Adt"]["id"])
            .ok()
            .and_then(|id| self.t.type_decls.get(id))
            .and_then(Option::as_ref)
            .is_some_and(|d| {
                d.item_meta.is_local && d.item_meta.name.last().is_some_and(l::PathPart::closure)
            })
    }
}
