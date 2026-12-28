//! Checked operations on already evaluated, typed Number operands.
use core_ir::{Arithmetic, Numeric, Type, UInt, ValueId, WordOp};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::BTreeMap;

pub(super) fn guard<'a>(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    slot: &'a mut Option<Symbol>,
    name: &str,
    check: fn(&Symbol) -> Stmt,
) -> Result<&'a Symbol, BuildError> {
    if slot.is_none() {
        let helper = m.symbol(name)?;
        let arg = m.symbol("value")?;
        decls.push(Stmt::function(
            &helper,
            vec![arg.clone()],
            vec![check(&arg)],
        ));
        *slot = Some(helper);
    }
    Ok(slot.as_ref().expect("installed numeric guard"))
}

fn trap(body: &mut Vec<Stmt>, condition: Expr) {
    body.push(Stmt::if_else(condition, vec![Stmt::rust_panic()], vec![]));
}

fn int32(value: Expr) -> Expr {
    Expr::binary(Binary::BitOr, value, Expr::i32(0))
}

fn uint32(value: Expr) -> Expr {
    Expr::binary(Binary::ShiftRightUnsigned, value, Expr::i32(0))
}

fn arithmetic(op: Arithmetic) -> Binary {
    match op {
        Arithmetic::Add => Binary::Add,
        Arithmetic::Sub => Binary::Sub,
        Arithmetic::Mul => Binary::Mul,
        Arithmetic::Div => Binary::Div,
        Arithmetic::Rem => Binary::Rem,
    }
}

pub(super) fn lower(
    m: &mut ModuleBuilder,
    op: Numeric,
    result: Type,
    vars: &BTreeMap<ValueId, Symbol>,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    let local = |id| Expr::local(&vars[&id]);
    let min = || Expr::i32(i32::MIN);
    let max = || Expr::i32(i32::MAX);
    Ok(match op {
        Numeric::Float64 { op, left, right } => {
            Expr::binary(arithmetic(op), local(left), local(right))
        }
        Numeric::NegF64(value) => Expr::negate(local(value)),
        Numeric::Saturate { value, target } => {
            // Clamp before truncating. NaN fails both comparisons and both
            // ToInt32 and ToUint32 convert NaN and either zero to +0.
            let clamp = |lo: Expr, hi: Expr| {
                Expr::conditional(
                    Expr::binary(Binary::Less, local(value), lo.clone()),
                    lo,
                    Expr::conditional(
                        Expr::binary(Binary::Greater, local(value), hi.clone()),
                        hi,
                        local(value),
                    ),
                )
            };
            match target {
                Type::I32 => int32(clamp(min(), max())),
                Type::UInt(UInt::U32) => {
                    uint32(clamp(Expr::i32(0), Expr::number(u32::MAX.into())?))
                }
                _ => unreachable!("validated saturation target"),
            }
        }
        Numeric::TryI32 { op, left, right } | Numeric::CheckedI32 { op, left, right } => {
            let a = || local(left);
            let b = || local(right);
            let (invalid, value) = if matches!(op, Arithmetic::Div | Arithmetic::Rem) {
                let invalid = Expr::logical_or(
                    Expr::binary(Binary::Equal, b(), Expr::i32(0)),
                    Expr::logical_and(
                        Expr::binary(Binary::Equal, a(), min()),
                        Expr::binary(Binary::Equal, b(), Expr::i32(-1)),
                    ),
                );
                let rem = Expr::binary(Binary::Rem, a(), b());
                // Exact integer numerator and quotient, even for negative inputs.
                // Normalize the sign of zero for both integer operations.
                let value = if op == Arithmetic::Rem {
                    int32(rem)
                } else {
                    int32(Expr::binary(
                        Binary::Div,
                        Expr::binary(Binary::Sub, a(), rem),
                        b(),
                    ))
                };
                (invalid, value)
            } else {
                // Every in-range product and the first overflowing integers are
                // exact binary64. Larger magnitudes cannot round into range.
                let n = m.symbol("checked")?;
                let raw = Expr::binary(arithmetic(op), a(), b());
                // A negative factor times zero produces -0. Adding +0
                // normalizes that sign without wrapping an overflowing product
                // before the range test. No later ToInt32 is needed in this case.
                let (candidate, value) = if op == Arithmetic::Mul {
                    (
                        Expr::binary(Binary::Add, raw, Expr::i32(0)),
                        Expr::local(&n),
                    )
                } else {
                    (raw, int32(Expr::local(&n)))
                };
                body.push(Stmt::constant(&n, candidate));
                let invalid = Expr::logical_or(
                    Expr::binary(Binary::Less, Expr::local(&n), min()),
                    Expr::binary(Binary::Greater, Expr::local(&n), max()),
                );
                (invalid, value)
            };
            if matches!(result, Type::Option(core_ir::OptionPayload::I32)) {
                Expr::conditional(
                    invalid,
                    Expr::null(),
                    Expr::object(vec![("value".into(), value)])?,
                )
            } else {
                trap(body, invalid);
                value
            }
        }
        Numeric::SignedWord { op, left, right } => {
            if matches!(op, WordOp::Shl | WordOp::Shr) {
                trap(
                    body,
                    Expr::logical_or(
                        Expr::binary(Binary::Less, local(right), Expr::i32(0)),
                        Expr::binary(Binary::GreaterEqual, local(right), Expr::i32(32)),
                    ),
                );
            }
            let kind = match op {
                WordOp::And => Binary::BitAnd,
                WordOp::Or => Binary::BitOr,
                WordOp::Xor => Binary::BitXor,
                WordOp::Shl => Binary::ShiftLeft,
                WordOp::Shr if result == Type::I32 => Binary::ShiftRight,
                WordOp::Shr => Binary::ShiftRightUnsigned,
            };
            let value = Expr::binary(kind, local(left), local(right));
            if op == WordOp::Shl && result == Type::UInt(UInt::U32) {
                uint32(value)
            } else {
                value
            }
        }
        Numeric::Cast { value, target } => match target {
            Type::F64 => local(value),
            Type::I32 => int32(local(value)),
            Type::UInt(UInt::U32) => uint32(local(value)),
            _ => unreachable!("validated numeric cast"),
        },
    })
}
