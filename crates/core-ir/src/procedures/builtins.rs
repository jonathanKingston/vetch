use super::*;

impl Checked {
    /// Method contracts use the same concrete element and tuple types as
    /// direct calls. A callback must have a single statically known target.
    pub(super) fn builtin(&self, op: Builtin, args: &[Type], out: &Type) -> Check {
        use Builtin::*;
        use Scalar::{Bool, U8, U32, Usize};
        use Type::{Array, Number, Product, Ref, Slice};
        let valid = match (op, args, out) {
            (UnwrapOption, [Product(Layout::Option, x)], r)
            | (UnwrapResult, [Product(Layout::Result, x)], r) => x.first() == Some(r),
            (OptionDefault, [Product(Layout::Option, x), d], r)
            | (ResultDefault, [Product(Layout::Result, x), d], r) => x.first() == Some(r) && d == r,
            (BranchResult, [Product(Layout::Result, x)], Product(Layout::Control, y)) => {
                x.len() == 2
                    && y.len() == 2
                    && x[0] == y[1]
                    && matches!(&y[0],Product(Layout::Result,z) if z.len()==2 && z[1]==x[1])
            }
            (Residual, [Product(Layout::Result, x)], Product(Layout::Result, y)) => {
                x.len() == 2 && y.len() == 2 && x[1] == y[1]
            }
            (Apply(which, id), [Product(Layout::Option, items), rest @ ..], r) => {
                let callback = self.function(id)?;
                let Some((closure, defaults)) = rest.split_last() else {
                    return Err("missing closure".into());
                };
                let param = Product(Layout::Tuple, items.clone());
                let returned = &callback.locals[0];
                items.len() == 1
                    && callback.args == 2
                    && callback.locals[1] == *closure
                    && callback.locals[2] == param
                    && match which {
                        Combinator::Map => {
                            defaults.is_empty()
                                && matches!(r,Product(Layout::Option,fields) if fields.as_slice()==std::slice::from_ref(returned))
                        }
                        Combinator::MapOr => {
                            defaults == std::slice::from_ref(returned) && r == returned
                        }
                        Combinator::NoneOr | Combinator::SomeAnd => {
                            defaults.is_empty() && r == &Number(Bool) && r == returned
                        }
                    }
            }
            (RangeInclusive, [a, b], Product(Layout::Inclusive, t)) => {
                a == b && t.as_slice() == std::slice::from_ref(a)
            }
            (
                Reverse,
                [a @ Product(Layout::Range | Layout::Inclusive, _)],
                Product(Layout::Reverse, t),
            ) => t.as_slice() == std::slice::from_ref(a),
            (Enumerate, [a], Product(Layout::Enumerate, t)) => {
                t.as_slice() == std::slice::from_ref(a)
            }
            (Zip, [a, b], Product(Layout::Zip, t)) => t.len() == 2 && a == &t[0] && b == &t[1],
            (Next, [Ref { mutable: true, to }], Product(Layout::Option, t)) => {
                t.len() == 1 && item(to).as_ref() == Some(&t[0])
            }
            (Identity, [a], b) if a == b => matches!(
                a,
                Product(
                    Layout::Range
                        | Layout::Inclusive
                        | Layout::Reverse
                        | Layout::Enumerate
                        | Layout::Zip
                        | Layout::Iterator
                        | Layout::MutIterator
                        | Layout::Chunks,
                    _
                )
            ),
            (Identity, [Ref { mutable: m, to: a }], Ref { mutable: n, to: b }) => {
                m == n && matches!((&**a,&**b),(Array(x,_),Slice(y)) if x==y)
            }
            (Items, [Ref { mutable, to }], Product(layout, t)) => {
                let want = if *mutable {
                    Layout::MutIterator
                } else {
                    Layout::Iterator
                };
                *layout == want && t.as_slice() == std::slice::from_ref(to.element()?)
            }
            (Chunks, [Ref { mutable: false, to }, Number(Usize)], Product(Layout::Chunks, t)) => {
                t.as_slice() == std::slice::from_ref(to.element()?)
            }
            (Index, [Ref { mutable: m, to: a }, Number(Usize)], Ref { mutable: n, to: b }) => {
                m == n && a.element()? == &**b
            }
            (Repeat(n), [x], Array(t, count)) => n == *count && x == &**t && matches!(x, Number(_)),
            (IntoArray(n), [Ref { mutable: false, to }], Product(Layout::Result, t)) => {
                t.len() == 2
                    && matches!(&t[0],Array(a,count) if n==*count && to.element()?==&**a)
                    && matches!(&t[1], Product(Layout::SliceError, _))
            }
            (RotateRight, [Number(U32), Number(U32)], Number(U32)) => true,
            (FromBigEndian, [Array(t, 4)], Number(U32)) => **t == Number(U8),
            _ => false,
        };
        if !valid {
            return Err(format!("invalid {op:?} contract {args:?} -> {out:?}"));
        }
        Ok(())
    }
}

pub(super) fn item(t: &Type) -> Option<Type> {
    let Type::Product(k, params) = t else {
        return None;
    };
    let first = params.first()?;
    Some(match k {
        Layout::Range | Layout::Inclusive => first.clone(),
        Layout::Reverse => item(first)?,
        Layout::Iterator | Layout::MutIterator => Type::Ref {
            mutable: *k == Layout::MutIterator,
            to: Box::new(first.clone()),
        },
        Layout::Chunks => Type::Ref {
            mutable: false,
            to: Box::new(Type::Slice(Box::new(first.clone()))),
        },
        Layout::Enumerate => Type::Product(
            Layout::Tuple,
            vec![Type::Number(Scalar::Usize), item(first)?],
        ),
        Layout::Zip => Type::Product(Layout::Tuple, vec![item(first)?, item(params.get(1)?)?]),
        _ => return None,
    })
}
