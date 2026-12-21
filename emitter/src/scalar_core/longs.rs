//! Fixed-width u64 operations, independent of the pointer profile.
mod widen;
use super::{Env, Lower, Result, c, l, ty, words};
pub(crate) use widen::byte_to_size;

const LONG: c::Type = c::Type::UInt(c::UInt::U64);

pub(super) fn shift(op: &l::BinaryOp, left: &l::Operand) -> Option<c::ShiftDirection> {
    let direction = match op {
        l::BinaryOp::Shl(l::Overflow::Panic) => c::ShiftDirection::Left,
        l::BinaryOp::Shr(l::Overflow::Panic) => c::ShiftDirection::Right,
        _ => return None,
    };
    (ty(left.ty()).ok() == Some(LONG)).then_some(direction)
}

impl Lower<'_> {
    pub(super) fn shift64(
        &mut self,
        direction: c::ShiftDirection,
        a: &l::Operand,
        b: &l::Operand,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let (left, lt) = self.operand(a, env, out)?;
        // Rust defaults an unsuffixed count to i32. Normalize only an exact
        // nonnegative literal small enough to shift a u64 without a panic.
        let (right, rt) = if let Some(count) = words::count(b) {
            if count >= u64::BITS {
                return Err("i32 shift count literal out of range".into());
            }
            let value = c::Value::UInt {
                ty: c::UInt::U64,
                value: count.into(),
            };
            (self.push(c::Operation::Literal(value), out), LONG)
        } else {
            self.operand(b, env, out)?
        };
        if (lt, rt) != (LONG, LONG) {
            return Err("u64 shift requires a u64 count or an in-range i32 literal".into());
        }
        let op = c::Operation::Shift64 {
            direction,
            left,
            right,
        };
        Ok((self.push(op, out), LONG))
    }
}
