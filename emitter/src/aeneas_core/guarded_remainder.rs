//! Direct i32 remainder. The pinned functional operation omits Rust's
//! MIN % -1 panic. The erased check needs an independent Charon witness.
//! This admission is intentionally separate from plain functional equality.
use super::*;
use crate::compilation::Program;
use serde_json::json;
use signed_signature::SignedWord;

const FORM: &str = "expected an ordered direct signed remainder";
const ORIGINAL: &str = "missing matching checked Rust remainder";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Guarded {
    guarded_signed_rem: Document<Declaration<SignedWord, SignedWord>>,
}

// Look through scalar copies only, with distinct parameters in source
// order, a single checked remainder, and its result returned unchanged.
fn authentic(function: &c::Function) -> bool {
    let [block] = function.blocks.as_slice() else {
        return false;
    };
    let [(x, c::Type::I32), (y, c::Type::I32)] = block.parameters.as_slice() else {
        return false;
    };
    if x == y
        || function.parameters != [c::Type::I32, c::Type::I32]
        || function.result != c::Type::I32
    {
        return false;
    }
    let mut aliases = BTreeMap::from([(*x, *x), (*y, *y)]);
    let mut result = None;
    for step in &block.instructions {
        let origin = match step.operation {
            c::Operation::Copy(from) => {
                let Some(&id) = aliases.get(&from) else {
                    return false;
                };
                id
            }
            c::Operation::Numeric(c::Numeric::CheckedI32 {
                op: c::Arithmetic::Rem,
                left,
                right,
            }) if result.is_none()
                && aliases.get(&left) == Some(x)
                && aliases.get(&right) == Some(y) =>
            {
                result = Some(step.result);
                step.result
            }
            _ => return false,
        };
        if aliases.insert(step.result, origin).is_some() {
            return false;
        }
    }
    matches!(block.terminator,c::Terminator::Return(ret) if result.is_some() && aliases.get(&ret)==result.as_ref())
}

// A checked method has two return paths. Follow their typed block arguments
// and require that only None can return the exact caller-provided literal.
// Ordinary Charon and the functional matcher need different block layouts.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Left,
    Right,
    Checked,
    Payload,
    Fallback,
}

fn checked_path(
    function: &c::ValidatedFunction,
    fallback: i32,
    present: bool,
    visited: &mut BTreeSet<usize>,
) -> Option<()> {
    use Origin::*;
    let mut block = c::BlockId(0);
    let mut arguments = vec![Left, Right];
    let mut checked = false;
    let mut matched = false;
    let mut path = BTreeSet::new();
    while path.insert(block.0) {
        visited.insert(block.0);
        let body = function.ir().blocks.get(block.0)?;
        if body.parameters.len() != arguments.len() {
            return None;
        }
        let mut values: BTreeMap<_, _> = body
            .parameters
            .iter()
            .map(|(id, _)| *id)
            .zip(arguments)
            .collect();
        for step in &body.instructions {
            let value = match step.operation {
                c::Operation::Copy(id) => *values.get(&id)?,
                c::Operation::Literal(c::Value::I32(value)) if value == fallback => Fallback,
                c::Operation::Numeric(c::Numeric::TryI32 {
                    op: c::Arithmetic::Rem,
                    left,
                    right,
                }) if !checked
                    && values.get(&left) == Some(&Left)
                    && values.get(&right) == Some(&Right) =>
                {
                    checked = true;
                    Checked
                }
                _ => return None,
            };
            values.insert(step.result, value);
        }
        let mut next = vec![];
        let edge = match &body.terminator {
            c::Terminator::Jump(edge) => edge,
            c::Terminator::MatchOptionalRecord { option, some, none }
                if !matched && values.get(option) == Some(&Checked) =>
            {
                matched = true;
                if present {
                    next.push(Payload);
                    some
                } else {
                    none
                }
            }
            c::Terminator::Return(ret) if matched => {
                let expected = if present { Payload } else { Fallback };
                return (values.get(ret) == Some(&expected)).then_some(());
            }
            _ => return None,
        };
        for id in &edge.arguments {
            next.push(*values.get(id)?);
        }
        arguments = next;
        block = edge.target;
    }
    None
}

pub(super) fn matches_operation(function: &c::Function, fallback: Option<i32>) -> bool {
    let Some(n) = fallback else {
        return authentic(function);
    };
    if function.parameters != [c::Type::I32, c::Type::I32] || function.result != c::Type::I32 {
        return false;
    }
    let Ok(valid) = function.clone().validate(c::PointerWidth::Bits64) else {
        return false;
    };
    let mut visited = BTreeSet::new();
    checked_path(&valid, n, false, &mut visited).is_some()
        && checked_path(&valid, n, true, &mut visited).is_some()
        && visited.len() == function.blocks.len()
}

pub(super) fn fallback(body: &Value) -> Result<Option<i32>> {
    if body == &json!(["signed_rem", ["param", 0], ["param", 1]]) {
        return Ok(None);
    }
    let n = body
        .pointer("/3/2/1/1")
        .and_then(Value::as_i64)
        .and_then(|i| i32::try_from(i).ok())
        .ok_or(FORM)?;
    let expected = json!(["bind", {"option":"i32"},
        ["try_signed_rem", ["param",0], ["param",1]],
        ["match_option",["local",0],["ret",["signed_literal",n]],["ret",["local",1]]]]);
    if *body != expected {
        return Err(FORM.into());
    }
    Ok(Some(n))
}

pub(crate) fn lower(input: &[u8], roots: &[String], files: &SourceArtifacts) -> Result<Program> {
    let Guarded {
        guarded_signed_rem: doc,
    } = serde_json::from_slice(input).map_err(|_| FORM)?;
    let [root] = roots else {
        return Err(FORM.into());
    };
    let [f] = doc.functions.as_slice() else {
        return Err(FORM.into());
    };
    let (namespace, key) = root.split_once('.').ok_or(FORM)?;
    if doc.version != 1
        || !doc.hosts.is_empty()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || namespace.is_empty()
        || key.is_empty()
        || key.contains('.')
        || &f.name != root
        || f.parameters.len() != 2
    {
        return Err(FORM.into());
    }

    let fallback = fallback(&f.body)?;
    let source = source_provenance::bound_source(doc.source_target.as_ref(), Some(files))?;
    let krate = &source.translated.crate_name;
    let mut matches = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.item_meta
                .name
                .first()
                .and_then(crate::llbc::PathPart::ident)
                == Some(krate.as_str())
            && qualified_rust_declaration(namespace, &source, d.def_id).as_ref() == Some(root)
    });
    let decl = matches.next().ok_or(ORIGINAL)?;
    if matches.next().is_some()
        || !decl.item_meta.attr_info.public
        || decl.src != "Normal"
        || !files.lean_module.starts_with(&format!(
            "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [{krate}]\n"
        ))
        || !files
            .lean_module
            .lines()
            .any(|line| line == format!("namespace {namespace}"))
    {
        return Err(ORIGINAL.into());
    }
    let witness =
        crate::llbc_unit::lower_unit(&source, &[key.to_owned()], c::PointerWidth::Bits64)?;
    if !matches!(witness.functions.as_slice(),[function] if matches_operation(function, fallback)) {
        return Err(ORIGINAL.into());
    }
    // Emit only the operation reified from the functional document.
    let signed = Scalar::Named(Primitive::I32);
    let program = lower_scalar_document(
        Document {
            version: doc.version,
            functions: vec![Declaration {
                name: f.name.clone(),
                parameters: vec![signed; 2],
                result: signed,
                body: f.body.clone(),
            }],
            records: doc.records,
            enums: doc.enums,
            hosts: doc.hosts,
            source_target: doc.source_target,
        },
        roots,
        Features::GuardedRemainder,
    )?;
    if !matches!(program.functions.as_slice(),[function] if matches_operation(function, fallback)) {
        return Err(FORM.into());
    }
    Ok(program)
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::{Arithmetic, Block, Instruction, Numeric, Operation, Terminator, Type, ValueId};

    #[test]
    fn checked_remainder_fallback_is_a_signed_literal_and_some_returns_the_payload() {
        let mut body = json!(["bind",{"option":"i32"},["try_signed_rem",["param",0],["param",1]],
            ["match_option",["local",0],["ret",["signed_literal", -2147483648_i64]],["ret",["local",1]]]]);
        assert_eq!(fallback(&body), Ok(Some(i32::MIN)));
        body[3][2][1][1] = json!(2147483648_i64);
        assert!(fallback(&body).is_err());
        body[3][2][1][1] = json!(8);
        body[3][3][1] = json!(["param", 1]);
        assert!(fallback(&body).is_err());
    }

    #[test]
    fn only_the_original_checked_and_returned_operands_supply_the_guard() {
        let check = |op, left, right, ret| {
            authentic(&c::Function {
                parameters: vec![Type::I32, Type::I32],
                result: Type::I32,
                blocks: vec![Block {
                    parameters: vec![(ValueId(0), Type::I32), (ValueId(1), Type::I32)],
                    instructions: vec![
                        Instruction {
                            result: ValueId(2),
                            operation: Operation::Copy(ValueId(0)),
                        },
                        Instruction {
                            result: ValueId(3),
                            operation: Operation::Numeric(Numeric::CheckedI32 {
                                op,
                                left: ValueId(left),
                                right: ValueId(right),
                            }),
                        },
                        Instruction {
                            result: ValueId(4),
                            operation: Operation::Copy(ValueId(3)),
                        },
                    ],
                    terminator: Terminator::Return(ValueId(ret)),
                }],
            })
        };
        assert!(check(Arithmetic::Rem, 2, 1, 4));
        assert!(!check(Arithmetic::Rem, 1, 2, 4));
        assert!(!check(Arithmetic::Rem, 2, 0, 4));
        assert!(!check(Arithmetic::Rem, 2, 1, 2));
        assert!(!check(Arithmetic::Div, 2, 1, 4));
    }
}
