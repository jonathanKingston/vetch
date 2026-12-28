//! Only sites already tied to the original source and its cleanup plan.
use super::{CALL, FLOW, Method, Result, l};
use crate::scalar_core::{Env, Lower, c};
impl Lower<'_> {
    pub(in crate::scalar_core) fn pattern_call(
        &mut self,
        method: Method,
        call: &l::CallStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        self.check_unwind_storage(call)?;
        let mut args = vec![];
        for operand in &call.call.args {
            args.push(self.operand(operand, env, out)?.0);
        }
        let op = match (method, args.as_slice()) {
            (Method::New, []) => {
                let empty = self.push(c::Operation::Literal(c::Value::Str("".into())), out);
                c::Operation::StringFromStr(empty)
            }
            (Method::Add, &[owned, view]) => c::Operation::StringAppendStr { owned, view },
            (Method::Search(kind), &[text, needle]) => {
                c::Operation::StrSearch { kind, text, needle }
            }
            (Method::Replace, &[text, pattern, replacement]) => c::Operation::StrReplace {
                text,
                pattern,
                replacement,
            },
            (Method::Prefix, &[text, prefix]) => c::Operation::StrStripPrefix { text, prefix },
            (Method::Suffix, &[text, suffix]) => c::Operation::StrStripSuffix { text, suffix },
            (Method::Split, &[text, delimiter]) => c::Operation::StrSplitOnce {
                text,
                delimiter,
                pair: self.records.split_pair.ok_or(FLOW)?,
            },
            _ => return Err(CALL.into()),
        };
        Ok((self.push(op, out), self.locate(&call.dest)?.2))
    }
    pub(in crate::scalar_core) fn pattern_copy(
        &mut self,
        payload: l::Id,
        field: Option<usize>,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let &(value, ty) = env.get(&payload).ok_or(FLOW)?;
        let view = match (ty, field) {
            (c::Type::Str, None) => value,
            (c::Type::UInt(c::UInt::U32), None) => return Ok((value, ty)),
            (c::Type::Record(pair), Some(field)) if Some(pair) == self.records.split_pair => {
                let string = self.push(
                    c::Operation::RecordField {
                        record: value,
                        field,
                    },
                    out,
                );
                self.push(c::Operation::StringAsStr(string), out)
            }
            _ => return Err(FLOW.into()),
        };
        Ok((view, c::Type::Str))
    }
}
