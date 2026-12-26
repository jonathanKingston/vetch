use super::*;

impl Scalar {
    fn integer(self) -> bool {
        !matches!(self, Self::F64 | Self::Bool)
    }

    pub(super) fn binary(self, op: Binary, mode: Overflow, rhs: Scalar) -> bool {
        use Binary::*;
        use Overflow::*;
        match op {
            Shl | Shr => self.integer() && rhs.integer() && mode == Panic,
            _ if self != rhs => false,
            Eq | Ne | Lt | Le | Gt | Ge => mode == Panic,
            And | Or | Xor => self != Self::F64 && mode == Wrap,
            _ if self == Self::Bool => false,
            _ if self == Self::F64 => mode == Wrap,
            Div | Rem => mode != Wrap,
            Add | Sub | Mul => true,
        }
    }
}

impl Checked {
    pub(super) fn check_type(&self, t: &Type) -> Check {
        use Layout::*;
        use Type::*;
        let (shape, args) = match t {
            Number(_) => return Ok(()),
            Ref { to, .. } | Slice(to) => return self.check_type(to),
            Array(element, n) => {
                require(
                    *n <= 65536 && matches!(**element, Number(_) | Array(..)),
                    "unsupported array layout",
                )?;
                return self.check_type(element);
            }
            Product(k, fields) => (k, fields.as_slice()),
        };
        let valid = match (shape, args) {
            (Tuple, _)
            | (Option | Iterator | MutIterator | Chunks, [_])
            | (Result | Control | Zip, [_, _])
            | (SliceError | Never, []) => true,
            (Struct(id), []) => self.layouts.get(id).is_some_and(|v| v.len() == 1),
            (Enum(id), []) => self.layouts.get(id).is_some_and(|v| !v.is_empty()),
            (Range | Inclusive, [Number(t)]) => t.integer(),
            (Reverse, [Product(Range | Inclusive, _)]) => true,
            (Enumerate, [_]) => true,
            _ => false,
        };
        require(valid, "invalid procedure type or layout arity")?;
        for field in args {
            self.check_type(field)?;
        }
        if matches!(shape, Enumerate | Zip) {
            require(builtins::item(t).is_some(), "expected iterator adapter")?;
        }
        Ok(())
    }
}
