//! Authenticate owned String moves and returned shared views without treating a mutable
//! reference's returned state as a public value. Both sides must have the
//! same straight-line role. Only the functional program reaches Oxc.
use super::{Intrinsics, Result, l, lower, selected_root};
use crate::compilation::{Manifest, Program, payloads::result_roots};
use core_ir::{
    Arithmetic, Function, Instruction, Operation, Overflow, Terminator, Type, UInt, Value, ValueId,
};
use std::collections::BTreeSet;

const BAD: &str = "expected an owned String move and matching closed scalar exports";
const WORD: Type = Type::UInt(UInt::U32);

#[derive(PartialEq)]
enum Role {
    Move,
    IsEmpty,
    Replace {
        pattern: std::sync::Arc<str>,
        replacement: std::sync::Arc<str>,
    },
    Offset(Arithmetic, u32),
}

fn role(body: &Function) -> Result<Role> {
    let [block] = body.blocks.as_slice() else {
        return Err(BAD.into());
    };
    let [(arg, ty)] = *block.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let Terminator::Return(out) = block.terminator else {
        return Err(BAD.into());
    };
    if ty == Type::Str && body.parameters == [ty] {
        match (body.result, block.instructions.as_slice()) {
            (Type::Bool, [test])
                if test.result == out
                    && matches!(test.operation, Operation::StrIsEmpty(input) if input == arg) =>
            {
                return Ok(Role::IsEmpty);
            }
            (Type::String, [value, needle, call]) if call.result == out => {
                let Operation::Literal(Value::Str(replacement)) = &value.operation else {
                    return Err(BAD.into());
                };
                let Operation::Literal(Value::Str(pattern)) = &needle.operation else {
                    return Err(BAD.into());
                };
                if matches!(call.operation, Operation::StrReplace {text, pattern, replacement}
                    if text == arg && pattern == needle.result && replacement == value.result)
                {
                    return Ok(Role::Replace {
                        pattern: pattern.clone(),
                        replacement: replacement.clone(),
                    });
                }
            }
            _ => {}
        }
        return Err(BAD.into());
    }
    if body.parameters != [ty] || body.result != ty {
        return Err(BAD.into());
    }
    // Charon can materialize both scalar copies. Check their dataflow
    // exactly. Never erase a copy on a String, a projection or a call.
    let (arg, instructions, out) = match block.instructions.as_slice() {
        [before, middle @ .., after] if ty == WORD && middle.len() == 2 => {
            let Operation::Copy(input) = before.operation else {
                return Err(BAD.into());
            };
            let Operation::Copy(output) = after.operation else {
                return Err(BAD.into());
            };
            if input != arg || after.result != out {
                return Err(BAD.into());
            }
            (before.result, middle, output)
        }
        other => (arg, other, out),
    };
    match (ty, instructions) {
        (Type::String, []) if arg == out => Ok(Role::Move),
        (WORD, [k, step]) if step.result == out => {
            let Operation::Literal(Value::UInt {
                ty: UInt::U32,
                value,
            }) = k.operation
            else {
                return Err(BAD.into());
            };
            let Operation::Binary {
                ty: UInt::U32,
                op: op @ (Arithmetic::Add | Arithmetic::Sub),
                overflow: Overflow::Checked,
                left,
                right,
            } = step.operation
            else {
                return Err(BAD.into());
            };
            if left != arg || right != k.result {
                return Err(BAD.into());
            }
            Ok(Role::Offset(op, u32::try_from(value).map_err(|_| BAD)?))
        }
        _ => Err(BAD.into()),
    }
}

// The pure function alone does not establish a shared (rather than
// mutable) Rust loan. The original return must select the same view.
fn check_view(body: &mut Function, original: &Function) -> Result<()> {
    const VIEW: &str = "Aeneas view disagrees with the original shared string return";
    let [block] = body.blocks.as_mut_slice() else {
        return Err(VIEW.into());
    };
    let [checked] = original.blocks.as_slice() else {
        return Err(VIEW.into());
    };
    if body.parameters != [Type::Str]
        || body.result != Type::Str
        || original.parameters != body.parameters
        || original.result != Type::String
    {
        return Err(VIEW.into());
    }
    let [(input, Type::Str)] = block.parameters.as_slice() else {
        return Err(VIEW.into());
    };
    let Terminator::Return(view) = block.terminator else {
        return Err(VIEW.into());
    };
    let (copy, prefix) = checked.instructions.split_last().ok_or(VIEW)?;
    let Operation::StringFromStr(source) = copy.operation else {
        return Err(VIEW.into());
    };
    let [(root, Type::Str)] = checked.parameters.as_slice() else {
        return Err(VIEW.into());
    };
    if !matches!(checked.terminator,Terminator::Return(v) if v==copy.result) {
        return Err(VIEW.into());
    }
    match (block.instructions.as_slice(), prefix) {
        ([], []) if view == *input && source == *root => {}
        ([trim], [other])
            if matches!(trim.operation, Operation::StrTrim(arg) if arg==*input)
                && matches!(other.operation,Operation::StrTrim(arg) if arg==*root)
                && trim.result == view
                && other.result == source => {}
        _ => return Err(VIEW.into()),
    }
    let owned = ValueId(view.0.max(input.0).checked_add(1).ok_or(VIEW)?);
    block.instructions.push(Instruction {
        result: owned,
        operation: Operation::StringFromStr(view),
    });
    block.terminator = Terminator::Return(owned);
    body.result = Type::String;
    Ok(())
}

pub(in crate::compilation) fn verify(
    source: &l::Source,
    manifest: &Manifest,
    program: &mut Program,
) -> Result<()> {
    let n = manifest.roots.len();
    let mut seen = BTreeSet::new();
    if manifest.exports.len() != n
        || program.functions.len() != n
        || !manifest
            .exports
            .iter()
            .all(|e| e.function < n && seen.insert(e.function))
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_extern)
    {
        return Err(BAD.into());
    }
    let mut text = Intrinsics::identify(source)?;
    let mut has_text = false;
    for (name, body) in result_roots(&manifest.roots)?
        .iter()
        .zip(&mut program.functions)
    {
        let declaration = selected_root(source, name)?;
        if body.result == Type::Str {
            let sig: l::Signature =
                serde_json::from_value(declaration.signature.clone()).map_err(|_| BAD)?;
            if !super::promoted_str::shared_ref(sig.output.get())
                || !matches!(sig.inputs.as_slice(),[arg] if super::promoted_str::shared_ref(arg.get()))
            {
                return Err("expected a shared str input and output".into());
            }
            let checked = lower(source, declaration, &mut text, None)?;
            check_view(body, &checked)?;
            has_text = true;
            continue;
        }
        let functional = role(body)?;
        let original = match functional {
            Role::Move => {
                // The LLBC reader checks nominal String, the argument move,
                // conditional drop glue and unwind. No mutable parameter fits.
                let sig: l::Signature =
                    serde_json::from_value(declaration.signature.clone()).map_err(|_| BAD)?;
                if !matches!(sig.inputs.as_slice(), [arg] if text.is_string(arg.get()))
                    || !text.is_string(sig.output.get())
                {
                    return Err("expected an owned String input and output".into());
                }
                let checked = lower(source, declaration, &mut text, None)?;
                has_text = true;
                role(&checked)?
            }
            Role::IsEmpty | Role::Replace { .. } => {
                // Recheck the original Pattern declaration, caller, loans,
                // exact promoted literals and their positions independently.
                let checked = lower(source, declaration, &mut text, None)?;
                has_text = true;
                role(&checked)?
            }
            Role::Offset(..) => role(crate::scalar_core::lower(declaration)?.ir())?,
        };
        if functional != original {
            return Err(BAD.into());
        }
    }
    if !has_text {
        return Err(BAD.into());
    }
    Ok(())
}
