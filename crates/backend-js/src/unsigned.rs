//! Canonical unsigned representation for validated, explicitly profiled Core.
//! Public guards admit without coercion. Private kernels require canonical inputs.
use core_ir::{Arithmetic, PointerWidth, UInt};
use js_tooling::{Binary, BuildError, Expr, MAX_SAFE_INTEGER, ModuleBuilder, Stmt, Symbol};

/// Both byte and word differences are exact Numbers. Their only possible
/// failure is a negative result. Addition must use the source width's limit.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Checked {
    AddU32,
    Sub,
    AddU8,
}

impl Checked {
    pub(super) fn kind(ty: UInt, op: Arithmetic) -> Self {
        match (ty, op) {
            (UInt::U32, Arithmetic::Add) => Self::AddU32,
            (UInt::U8, Arithmetic::Add) => Self::AddU8,
            (UInt::U8 | UInt::U32, Arithmetic::Sub) => Self::Sub,
            _ => unreachable!("validated checked addition or subtraction"),
        }
    }

    pub(super) fn declare(
        self,
        m: &mut ModuleBuilder,
        decls: &mut Vec<Stmt>,
    ) -> Result<Symbol, BuildError> {
        let (name, op, fails, limit) = match self {
            Self::AddU32 => (
                "checkedAddU32",
                Binary::Add,
                Binary::Greater,
                u64::from(u32::MAX),
            ),
            Self::AddU8 => (
                "checkedAddU8",
                Binary::Add,
                Binary::Greater,
                u64::from(u8::MAX),
            ),
            Self::Sub => ("checkedSubU32", Binary::Sub, Binary::Less, 0),
        };
        let f = m.symbol(name)?;
        let a = m.symbol("left")?;
        let b = m.symbol("right")?;
        let result = m.symbol("sum")?;
        decls.push(Stmt::function(
            &f,
            vec![a.clone(), b.clone()],
            vec![
                Stmt::constant(&result, Expr::binary(op, Expr::local(&a), Expr::local(&b))),
                Stmt::if_else(
                    Expr::binary(fails, Expr::local(&result), Expr::number(limit)?),
                    vec![Stmt::rust_panic()],
                    vec![],
                ),
                Stmt::return_(Expr::local(&result)),
            ],
        ));
        Ok(f)
    }
}

fn bits(ty: UInt, profile: PointerWidth) -> u32 {
    match ty {
        UInt::U8 => 8,
        UInt::U32 => 32,
        UInt::U64 => 64,
        UInt::Usize => match profile {
            PointerWidth::Bits32 => 32,
            PointerWidth::Bits64 => 64,
        },
    }
}

pub(crate) fn literal(ty: UInt, value: u64) -> Result<Expr, BuildError> {
    if ty != UInt::U64 && value <= MAX_SAFE_INTEGER {
        Expr::number(value)
    } else {
        Ok(Expr::bigint(u128::from(value)))
    }
}

/// Both inputs are canonical. In the short-circuit test, the subtraction
/// runs only for a safe Number, and the comparison also accepts a wide BigInt.
/// The wide path promotes the original operands before any lossy arithmetic.
fn checked_usize64_add(module: &mut ModuleBuilder, name: &Symbol) -> Result<Stmt, BuildError> {
    let left = module.symbol("left")?;
    let right = module.symbol("right")?;
    let sum = module.symbol("sum")?;
    let safe = Expr::logical_and(
        Expr::binary(
            Binary::LessEqual,
            Expr::local(&left),
            Expr::number(MAX_SAFE_INTEGER)?,
        ),
        Expr::binary(
            Binary::LessEqual,
            Expr::local(&right),
            Expr::binary(
                Binary::Sub,
                Expr::number(MAX_SAFE_INTEGER)?,
                Expr::local(&left),
            ),
        ),
    );
    let body = vec![
        Stmt::if_else(
            safe,
            vec![Stmt::return_(Expr::binary(
                Binary::Add,
                Expr::local(&left),
                Expr::local(&right),
            ))],
            vec![],
        ),
        Stmt::constant(
            &sum,
            Expr::binary(
                Binary::Add,
                Expr::bigint_from_unsigned(&left),
                Expr::bigint_from_unsigned(&right),
            ),
        ),
        Stmt::if_else(
            Expr::binary(
                Binary::Greater,
                Expr::local(&sum),
                Expr::bigint(u128::from(u64::MAX)),
            ),
            vec![Stmt::rust_panic()],
            vec![],
        ),
        Stmt::return_(Expr::local(&sum)),
    ];
    Ok(Stmt::function(name, vec![left, right], body))
}

#[derive(Default)]
pub(super) struct Usize64Helpers {
    add: Option<Symbol>,
    sub: Option<Symbol>,
    mul: Option<Symbol>,
    div: Option<Symbol>,
    rem: Option<Symbol>,
}

impl Usize64Helpers {
    pub(super) fn call(
        &mut self,
        m: &mut ModuleBuilder,
        decls: &mut Vec<Stmt>,
        op: Arithmetic,
        left: &Symbol,
        right: &Symbol,
    ) -> Result<Expr, BuildError> {
        let (slot, hint, binary) = match op {
            Arithmetic::Add => (&mut self.add, "checkedAddUsize64", Binary::Add),
            Arithmetic::Sub => (&mut self.sub, "checkedSubUsize64", Binary::Sub),
            Arithmetic::Mul => (&mut self.mul, "checkedMulUsize64", Binary::Mul),
            Arithmetic::Div => (&mut self.div, "checkedDivUsize64", Binary::Div),
            Arithmetic::Rem => (&mut self.rem, "checkedRemUsize64", Binary::Rem),
        };
        let helper = match slot {
            Some(helper) => helper,
            None => {
                let name = m.symbol(hint)?;
                decls.push(checked_usize64(m, &name, binary)?);
                slot.insert(name)
            }
        };
        Ok(Expr::call(
            Expr::local(helper),
            vec![Expr::local(left), Expr::local(right)],
        ))
    }
}

fn checked_usize64(m: &mut ModuleBuilder, name: &Symbol, op: Binary) -> Result<Stmt, BuildError> {
    if matches!(op, Binary::Add) {
        return checked_usize64_add(m, name);
    }
    let left = m.symbol("left")?;
    let right = m.symbol("right")?;
    let result = m.symbol("result")?;
    let mut body = vec![];
    let check = |condition| Stmt::if_else(condition, vec![Stmt::rust_panic()], vec![]);
    if matches!(op, Binary::Sub) {
        body.push(check(Expr::binary(
            Binary::Less,
            Expr::local(&left),
            Expr::local(&right),
        )));
        // Once underflow is excluded a safe left operand guarantees that
        // both operands are Numbers. Keep ordinary reverse indices cheap.
        body.push(Stmt::if_else(
            Expr::binary(
                Binary::LessEqual,
                Expr::local(&left),
                Expr::number(MAX_SAFE_INTEGER)?,
            ),
            vec![Stmt::return_(Expr::binary(
                Binary::Sub,
                Expr::local(&left),
                Expr::local(&right),
            ))],
            vec![],
        ));
    } else if matches!(op, Binary::Div | Binary::Rem) {
        // Test before division so JavaScript's built-in exception cannot escape.
        body.push(check(Expr::binary(
            Binary::LessEqual,
            Expr::local(&right),
            Expr::number(0)?,
        )));
    }
    body.push(Stmt::constant(
        &result,
        Expr::binary(
            op,
            Expr::bigint_from_unsigned(&left),
            Expr::bigint_from_unsigned(&right),
        ),
    ));
    if matches!(op, Binary::Mul) {
        body.push(check(Expr::binary(
            Binary::Greater,
            Expr::local(&result),
            Expr::bigint(u128::from(u64::MAX)),
        )));
    }
    // A wide input can have a small result. Restore the representation
    // invariant before subsequent arithmetic, strict comparison or return.
    body.push(Stmt::return_(Expr::conditional(
        Expr::binary(
            Binary::LessEqual,
            Expr::local(&result),
            Expr::bigint(u128::from(MAX_SAFE_INTEGER)),
        ),
        Expr::number_from_bigint(&result),
        Expr::local(&result),
    )));
    Ok(Stmt::function(name, vec![left, right], body))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CastKind {
    NumberU8,
    WideU8,
    WideU32,
    ToU64,
}

pub(crate) fn cast_kind(source: UInt, target: UInt, profile: PointerWidth) -> Option<CastKind> {
    if target == UInt::U64 {
        return Some(CastKind::ToU64);
    }
    let source = bits(source, profile);
    let target = bits(target, profile);
    if source <= target {
        None // Same representation, including Number -0; no conversion required.
    } else if source == 64 {
        Some(if target == 8 {
            CastKind::WideU8
        } else {
            CastKind::WideU32
        })
    } else {
        Some(CastKind::NumberU8)
    }
}

pub(crate) fn cast_helper(
    module: &mut ModuleBuilder,
    name: &Symbol,
    kind: CastKind,
) -> Result<Stmt, BuildError> {
    let value = module.symbol("value")?;
    if kind == CastKind::ToU64 {
        let result = Expr::bigint_from_unsigned(&value);
        return Ok(Stmt::function(
            name,
            vec![value],
            vec![Stmt::return_(result)],
        ));
    }
    let modulus = if kind == CastKind::WideU32 {
        1u64 << 32
    } else {
        256
    };
    let mut body = vec![];
    if kind != CastKind::NumberU8 {
        let remainder = module.symbol("remainder")?;
        body.push(Stmt::if_else(
            Expr::is_bigint(&value),
            vec![
                Stmt::constant(
                    &remainder,
                    Expr::binary(
                        Binary::Rem,
                        Expr::local(&value),
                        Expr::bigint(u128::from(modulus)),
                    ),
                ),
                // The remainder is nonnegative and < 2^32 before conversion.
                Stmt::return_(Expr::number_from_bigint(&remainder)),
            ],
            vec![],
        ));
    }
    body.push(Stmt::return_(Expr::binary(
        Binary::Rem,
        Expr::local(&value),
        Expr::number(modulus)?,
    )));
    Ok(Stmt::function(name, vec![value], body))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum GuardKind {
    U8,
    Usize32,
    Usize64,
}
pub(crate) fn guard_kind(ty: UInt, profile: PointerWidth) -> GuardKind {
    match (ty, profile) {
        (UInt::U8, _) => GuardKind::U8,
        (UInt::Usize, PointerWidth::Bits32) => GuardKind::Usize32,
        (UInt::Usize, PointerWidth::Bits64) => GuardKind::Usize64,
        _ => unreachable!("u32 retains its established boundary"),
    }
}
pub(crate) fn guard_helper(
    module: &mut ModuleBuilder,
    name: &Symbol,
    kind: GuardKind,
) -> Result<Stmt, BuildError> {
    let value = module.symbol("value")?;
    let mut body = match kind {
        GuardKind::U8 => vec![Stmt::check_u8(&value)],
        GuardKind::Usize32 => vec![Stmt::check_usize32(&value)],
        GuardKind::Usize64 => vec![Stmt::if_else(
            Expr::is_bigint(&value),
            vec![
                // Validate the complete u64 range before any Number conversion.
                Stmt::check_usize_bigint64(&value),
                Stmt::if_else(
                    Expr::binary(
                        Binary::LessEqual,
                        Expr::local(&value),
                        Expr::bigint(u128::from(MAX_SAFE_INTEGER)),
                    ),
                    vec![Stmt::return_(Expr::number_from_bigint(&value))],
                    vec![],
                ),
            ],
            vec![Stmt::check_usize_number64(&value)],
        )],
    };
    body.push(Stmt::return_(Expr::local(&value)));
    Ok(Stmt::function(name, vec![value], body))
}
