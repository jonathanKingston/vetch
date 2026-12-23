//! Number operations on validated u32 and u8 symbols. Operands are already evaluated.
use core_ir::{Arithmetic, UInt, WordOp};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};

fn guard(body: &mut Vec<Stmt>, condition: Expr) {
    body.push(Stmt::if_else(condition, vec![Stmt::rust_panic()], vec![]));
}

pub(super) fn bitwise(
    op: WordOp,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    if matches!(op, WordOp::Shl | WordOp::Shr) {
        // Check the original amount before JS masks it to five bits.
        guard(
            body,
            Expr::binary(Binary::GreaterEqual, Expr::local(b), Expr::number(32)?),
        );
    }
    let kind = match op {
        WordOp::And => Binary::BitAnd,
        WordOp::Or => Binary::BitOr,
        WordOp::Xor => Binary::BitXor,
        WordOp::Shl => Binary::ShiftLeft,
        WordOp::Shr => Binary::ShiftRightUnsigned,
    };
    let value = Expr::binary(kind, Expr::local(a), Expr::local(b));
    if op == WordOp::Shr {
        return Ok(value);
    }
    // The other four JS operators return signed int32.
    Ok(Expr::binary(
        Binary::ShiftRightUnsigned,
        value,
        Expr::number(0)?,
    ))
}

pub(super) fn arithmetic(
    m: &mut ModuleBuilder,
    ty: UInt,
    op: Arithmetic,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    match op {
        Arithmetic::Mul => {
            // Byte products are at most 65,025. Every in-range u32 product
            // is also exact. Larger u32 products round to at least 2^32.
            let limit = match ty {
                UInt::U8 => u64::from(u8::MAX),
                UInt::U32 => u64::from(u32::MAX),
                UInt::Usize => unreachable!("validated byte or word arithmetic"),
            };
            let product = m.symbol("product")?;
            body.push(Stmt::constant(
                &product,
                Expr::binary(Binary::Mul, Expr::local(a), Expr::local(b)),
            ));
            guard(
                body,
                Expr::binary(Binary::Greater, Expr::local(&product), Expr::number(limit)?),
            );
            Ok(Expr::local(&product))
        }
        Arithmetic::Div | Arithmetic::Rem => {
            guard(
                body,
                Expr::binary(Binary::Equal, Expr::local(b), Expr::number(0)?),
            );
            quotient_or_remainder(op, a, b)
        }
        _ => unreachable!("add and subtract have separate checked helpers"),
    }
}

fn quotient_or_remainder(op: Arithmetic, a: &Symbol, b: &Symbol) -> Result<Expr, BuildError> {
    let rem = Expr::binary(Binary::Rem, Expr::local(a), Expr::local(b));
    if op == Arithmetic::Rem {
        return Ok(rem);
    }
    // (a - a % b) / b has an exact integer numerator and quotient.
    // Return a zero dividend unchanged to preserve the JS sign of -0.
    let exact = Expr::binary(Binary::Sub, Expr::local(a), rem);
    Ok(Expr::conditional(
        Expr::binary(Binary::Equal, Expr::local(a), Expr::number(0)?),
        Expr::local(a),
        Expr::binary(Binary::Div, exact, Expr::local(b)),
    ))
}

pub(super) fn checked(
    m: &mut ModuleBuilder,
    op: Arithmetic,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    let (invalid, value) = match op {
        Arithmetic::Div | Arithmetic::Rem => (
            Expr::binary(Binary::Equal, Expr::local(b), Expr::number(0)?),
            quotient_or_remainder(op, a, b)?,
        ),
        Arithmetic::Add | Arithmetic::Sub | Arithmetic::Mul => {
            let arithmetic = match op {
                Arithmetic::Add => Binary::Add,
                Arithmetic::Sub => Binary::Sub,
                Arithmetic::Mul => Binary::Mul,
                _ => unreachable!(),
            };
            let v = m.symbol("candidate")?;
            body.push(Stmt::constant(
                &v,
                Expr::binary(arithmetic, Expr::local(a), Expr::local(b)),
            ));
            // Unsigned subtraction cannot exceed MAX, add/mul cannot go below
            // zero. Products outside the exact integer range still exceed MAX.
            let invalid = if op == Arithmetic::Sub {
                Expr::binary(Binary::Less, Expr::local(&v), Expr::number(0)?)
            } else {
                Expr::binary(
                    Binary::Greater,
                    Expr::local(&v),
                    Expr::number(u32::MAX.into())?,
                )
            };
            // The public u32 ABI also accepts -0. Match the legacy Some
            // normalization for these three operations only.
            (
                invalid,
                Expr::binary(Binary::Add, Expr::local(&v), Expr::number(0)?),
            )
        }
    };
    Ok(Expr::conditional(
        invalid,
        Expr::null(),
        Expr::object(vec![("value".into(), value)])?,
    ))
}

pub(super) fn wrapping(op: Arithmetic, a: &Symbol, b: &Symbol) -> Result<Expr, BuildError> {
    let bin = Expr::binary;
    let value = match op {
        Arithmetic::Add => bin(Binary::Add, Expr::local(a), Expr::local(b)),
        Arithmetic::Sub => bin(Binary::Sub, Expr::local(a), Expr::local(b)),
        Arithmetic::Mul => {
            // A direct f64 product can lose low bits. Each 16 x 32 partial
            // product is exact. Shifting the high partial discards only whole
            // multiples of 2^32 and the sum stays well below 2^53.
            let lo = bin(Binary::BitAnd, Expr::local(a), Expr::number(65535)?);
            let hi = bin(
                Binary::ShiftRightUnsigned,
                Expr::local(a),
                Expr::number(16)?,
            );
            let low = bin(Binary::Mul, lo, Expr::local(b));
            let high = bin(
                Binary::ShiftLeft,
                bin(Binary::Mul, hi, Expr::local(b)),
                Expr::number(16)?,
            );
            bin(Binary::Add, low, high)
        }
        _ => unreachable!("only wrapping add/sub/mul were admitted"),
    };
    Ok(bin(Binary::ShiftRightUnsigned, value, Expr::number(0)?))
}
