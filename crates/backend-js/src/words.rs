//! Number operations on validated u8/u32 symbols. Operands are already evaluated.
use core_ir::{Arithmetic, WordOp};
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

/// A byte sum is exact as a Number. Keep the addition and its range test
/// separate so JsCore can check the unbounded sum followed by the byte bound.
pub(super) fn byte_sum(
    m: &mut ModuleBuilder,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    let sum = m.symbol("sum")?;
    body.push(Stmt::mutable(&sum, Expr::local(a)));
    body.push(Stmt::add_assign(&sum, Expr::local(b)));
    Ok(Expr::local(&sum))
}

pub(super) fn check_byte(value: &Symbol, body: &mut Vec<Stmt>) -> Result<(), BuildError> {
    guard(
        body,
        Expr::binary(
            Binary::Greater,
            Expr::local(value),
            Expr::number(u8::MAX.into())?,
        ),
    );
    Ok(())
}

/// Emit each checked helper at most once per function. JsCore recognises
/// their complete bodies, including the panic path, before modelling calls.
#[derive(Default)]
pub(super) struct ArithmeticHelpers {
    mul: Option<Symbol>,
    div: Option<Symbol>,
    rem: Option<Symbol>,
}

impl ArithmeticHelpers {
    pub(super) fn call(
        &mut self,
        m: &mut ModuleBuilder,
        decls: &mut Vec<Stmt>,
        op: Arithmetic,
        a: &Symbol,
        b: &Symbol,
    ) -> Result<Expr, BuildError> {
        let (slot, hint) = match op {
            Arithmetic::Mul => (&mut self.mul, "checkedMulU32"),
            Arithmetic::Div => (&mut self.div, "checkedDivU32"),
            Arithmetic::Rem => (&mut self.rem, "checkedRemU32"),
            _ => unreachable!("only multiplication, division and remainder use these helpers"),
        };
        let helper = match slot {
            Some(helper) => helper,
            None => {
                let name = m.symbol(hint)?;
                let left = m.symbol("left")?;
                let right = m.symbol("right")?;
                let mut body = Vec::new();
                let result = arithmetic(m, op, &left, &right, &mut body)?;
                body.push(Stmt::return_(result));
                decls.push(Stmt::function(&name, vec![left, right], body));
                slot.insert(name)
            }
        };
        Ok(Expr::call(
            Expr::local(helper),
            vec![Expr::local(a), Expr::local(b)],
        ))
    }
}

fn arithmetic(
    m: &mut ModuleBuilder,
    op: Arithmetic,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    match op {
        Arithmetic::Mul => {
            // Every in-range product is exact in binary64. Larger products
            // round to at least 2^32 and must trap before any truncation.
            let product = m.symbol("product")?;
            body.push(Stmt::constant(
                &product,
                Expr::binary(Binary::Mul, Expr::local(a), Expr::local(b)),
            ));
            guard(
                body,
                Expr::binary(
                    Binary::Greater,
                    Expr::local(&product),
                    Expr::number(u32::MAX.into())?,
                ),
            );
            Ok(Expr::local(&product))
        }
        Arithmetic::Div | Arithmetic::Rem => {
            guard(
                body,
                Expr::binary(Binary::Equal, Expr::local(b), Expr::number(0)?),
            );
            // For an unsigned word a nonintegral a/b is at least 1/b
            // below the next integer. The rounding error is at most
            // (a/b) * 2^-53 < 1/b. Math.floor also preserves -0.
            Ok(if op == Arithmetic::Div {
                Expr::floor_div(a, b)
            } else {
                Expr::binary(Binary::Rem, Expr::local(a), Expr::local(b))
            })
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
