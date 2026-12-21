//! Width-checked unsigned LLBC arithmetic and bitwise operators.
use super::{Env, Lower, Result, c, l};

const U8: c::Type = c::Type::UInt(c::UInt::U8);
const U32: c::Type = c::Type::UInt(c::UInt::U32);
const U64: c::Type = c::Type::UInt(c::UInt::U64);
const USIZE: c::Type = c::Type::UInt(c::UInt::Usize);

pub(super) fn constant(value: u32) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value: u64::from(value),
    }
}

// Rust defaults the literal in `word << 16` to i32. Only an exact nonnegative
// i32 literal can reuse the unsigned count. Do not infer types from token text.
pub(super) fn count(rhs: &l::Operand) -> Option<u32> {
    let l::Operand::Const(c) = rhs else {
        return None;
    };
    let l::ConstantKind::Integer(l::IntegerConstant::Signed(k, s)) = &c.get().kind else {
        return None;
    };
    if !matches!(rhs.ty(),l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(w))) if w=="I32" && w==k)
    {
        return None;
    }
    let n = s.parse::<i32>().ok()?;
    if n.to_string() != *s {
        return None;
    }
    u32::try_from(n).ok()
}

fn checked_arithmetic(op: &l::BinaryOp) -> bool {
    use l::BinaryOp::{Div, Mul, Rem};
    matches!(
        op,
        Mul(l::Overflow::Panic) | Div(l::Overflow::Panic) | Rem(l::Overflow::Panic)
    )
}

pub(super) fn accepts(op: &l::BinaryOp, a: &l::Operand, b: &l::Operand) -> bool {
    use l::BinaryOp::*;
    let Ok(left @ (U8 | U32 | U64 | USIZE)) = super::ty(a.ty()) else {
        return false;
    };
    let rhs = super::ty(b.ty()).ok() == Some(left);
    if left == U64 {
        return rhs && matches!(op, Mul(l::Overflow::Panic) | BitXor);
    }
    if checked_arithmetic(op) {
        return rhs;
    }
    match op {
        BitAnd | BitOr | BitXor => left == U32 && rhs,
        Shl(l::Overflow::Panic) | Shr(l::Overflow::Panic) => {
            left == U32 && (rhs || count(b).is_some())
        }
        _ => false,
    }
}

impl Lower<'_> {
    pub(super) fn word_operation(
        &mut self,
        op: &l::BinaryOp,
        a: &l::Operand,
        b: &l::Operand,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let (left, lt) = self.operand(a, env, out)?;
        let (right, rt) = if let Some(amount) = count(b) {
            (self.push(c::Operation::Literal(constant(amount)), out), U32)
        } else {
            self.operand(b, env, out)?
        };
        let width = match (lt, rt) {
            (U8, U8) if checked_arithmetic(op) => c::UInt::U8,
            (U32, U32) => c::UInt::U32,
            (U64, U64) => c::UInt::U64,
            (USIZE, USIZE) if checked_arithmetic(op) => c::UInt::Usize,
            _ => return Err("word operation requires equal unsigned widths".into()),
        };
        let bits = |op| c::Operation::Word32 { op, left, right };
        let arithmetic = |op| c::Operation::Binary {
            op,
            left,
            right,
            ty: width,
            overflow: c::Overflow::Checked,
        };
        let operation = match op {
            l::BinaryOp::BitAnd => bits(c::WordOp::And),
            l::BinaryOp::BitOr => bits(c::WordOp::Or),
            l::BinaryOp::BitXor if lt == U64 => c::Operation::Xor64 { left, right },
            l::BinaryOp::BitXor => bits(c::WordOp::Xor),
            l::BinaryOp::Shl(l::Overflow::Panic) => bits(c::WordOp::Shl),
            l::BinaryOp::Shr(l::Overflow::Panic) => bits(c::WordOp::Shr),
            l::BinaryOp::Mul(l::Overflow::Panic) => arithmetic(c::Arithmetic::Mul),
            l::BinaryOp::Div(l::Overflow::Panic) => arithmetic(c::Arithmetic::Div),
            l::BinaryOp::Rem(l::Overflow::Panic) => arithmetic(c::Arithmetic::Rem),
            _ => return Err("unknown word operation".into()),
        };
        Ok((self.push(operation, out), lt))
    }
}
