//! Admit a borrowed, checked static host reply only as a direct argument
//! to a second checked host. Charon supplies the erased lifetime and import
//! witnesses. Only the functions lowered from the Aeneas document are emitted.
use super::{Binding, Linked, Result, c, llbc_host_capabilities, provenance};
use crate::{
    aeneas_core::{
        Features, LinkedProgram, SourceArtifacts, document, lower_document, parts,
        source_provenance,
    },
    llbc_unit,
};
use serde_json::{Value, json};

const SHAPE: &str = "expected an authenticated static text producer and sink";
const BINDING: &str = "static text caller disagrees with the checked Rust source";

// The producer's result is a static borrow, but it never escapes the body.
// In particular the literal must be the original promoted UTF-8 value.
fn direct(body: &Value, producer: &str, sink: &str, label: &str) -> bool {
    *body
        == json!([
            "bind",
            "str",
            ["call", producer, [["param", 0]]],
            [
                "call",
                sink,
                [["str_literal", label.as_bytes()], ["local", 0]]
            ]
        ])
}

// Check actual operand identity as well as signatures. Copies of the
// promoted literal, parameter, formatter result and unit are transparent.
// No conditional, discarded call or unrelated operation may intervene.
fn original_label(
    original: &c::Function,
    producer: c::HostCapabilityId,
    sink: c::HostCapabilityId,
) -> Option<&str> {
    use c::Operation::{Copy, HostCall, Literal};
    let [block] = original.blocks.as_slice() else {
        return None;
    };
    let [(input, c::Type::UInt(c::UInt::U32))] = block.parameters.as_slice() else {
        return None;
    };
    let mut origins = std::collections::BTreeMap::from([(*input, *input)]);
    let mut label = None;
    let mut text = None;
    let mut written = false;
    let mut units = vec![];
    for step in &block.instructions {
        let id = step.result;
        let origin = match &step.operation {
            Copy(from) => *origins.get(from)?,
            Literal(c::Value::Str(s)) if label.is_none() => {
                label = Some((id, s.as_ref()));
                id
            }
            Literal(c::Value::Unit) => {
                units.push(id);
                id
            }
            HostCall {
                capability,
                arguments,
            } if *capability == producer && text.is_none() => {
                let [arg] = arguments.as_slice() else {
                    return None;
                };
                if origins.get(arg)? != input {
                    return None;
                }
                text = Some(id);
                id
            }
            HostCall {
                capability,
                arguments,
            } if *capability == sink && !written => {
                let [target, value] = arguments.as_slice() else {
                    return None;
                };
                if *origins.get(target)? != label?.0 || *origins.get(value)? != text? {
                    return None;
                }
                written = true;
                units.push(id);
                id
            }
            _ => return None,
        };
        if origins.insert(id, origin).is_some() {
            return None;
        }
    }
    let c::Terminator::Return(ret) = block.terminator else {
        return None;
    };
    (written && units.contains(origins.get(&ret)?)).then_some(label?.1)
}

fn agrees(
    body: &Value,
    original: &c::Function,
    producer: (c::HostCapabilityId, &str),
    sink: (c::HostCapabilityId, &str),
) -> bool {
    if original
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .any(|step| matches!(step.operation, c::Operation::HostCall { .. }))
    {
        return original.parameters == [c::Type::UInt(c::UInt::U32)]
            && original.result == c::Type::Unit
            && original_label(original, producer.0, sink.0)
                .is_some_and(|label| direct(body, producer.1, sink.1, label));
    }
    // Charon retains the panic message in an explicit trap block even
    // though the checked public failure is just Rust panic.
    scalar(body, 128)
        && original.blocks.iter().all(|block| {
            block.instructions.iter().all(|ins| match &ins.operation {
                c::Operation::Call { .. } => false,
                c::Operation::Literal(c::Value::Str(_)) => {
                    matches!(block.terminator, c::Terminator::Trap(c::Trap::Explicit))
                }
                _ => true,
            })
        })
}

// Calls in this profile are only legal inside the preceding complete shape.
// Sibling pure branches, checked arithmetic and fixed subscripts still have
// to pass the normal expression, Core type and public ABI checks.
fn scalar(body: &Value, fuel: usize) -> bool {
    let Some(next) = fuel.checked_sub(1) else {
        return false;
    };
    match parts(body) {
        Ok(("bind", [_, a, b])) | Ok(("branch", [_, a, b])) => scalar(a, next) && scalar(b, next),
        Ok(
            ("ret", [_])
            | ("add" | "sub" | "word_array_get", [_, _])
            | ("panic" | "assert_fail", []),
        ) => true,
        _ => false,
    }
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: &SourceArtifacts,
    authorized: &[u8],
) -> Result<LinkedProgram> {
    let doc = document(input)?;
    if roots.is_empty()
        || roots.len() > 256
        || doc.functions.iter().map(|d| &d.name).ne(roots)
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || doc.hosts.len() != 2
    {
        return Err(SHAPE.into());
    }
    let rust = source_provenance::bound_source(doc.source_target.as_ref(), Some(artifacts))?;
    // Reuse the byte-pinned primitive authority and the existing checks on
    // shared binders, call sites, reborrows, promoted text and unwind edges.
    let approved = llbc_host_capabilities::resolve_primitive(&rust, authorized)?;
    if approved.len() != 2 || !approved.iter().any(|h| h.result.contract == "&'static str") {
        return Err(SHAPE.into());
    }
    let krate = &rust.translated.crate_name;
    let namespace = roots[0].split_once('.').ok_or(SHAPE)?.0;
    if namespace.is_empty()
        || !artifacts.lean_module.starts_with(&format!(
            "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\n-- [{krate}]\n"
        ))
    {
        return Err(SHAPE.into());
    }
    let mut names = Vec::with_capacity(roots.len());
    for root in roots {
        let (ns, key) = root.split_once('.').ok_or(SHAPE)?;
        if ns != namespace || key.is_empty() || key.contains('.') {
            return Err(SHAPE.into());
        }
        names.push(key.to_owned());
    }
    let (witness, capabilities, targets) =
        llbc_unit::lower_hosted(&rust, &names, c::PointerWidth::Bits64, &approved, false)?;
    if capabilities.len() != 2
        || targets.imports.len() != 2
        || witness.functions.len() != roots.len()
    {
        return Err(SHAPE.into());
    }
    let mut linked = Linked::default();
    let mut producer = None;
    let mut sink = None;
    for spec in &doc.hosts {
        let (id, cap) = capabilities
            .iter()
            .enumerate()
            .find(|(_, c)| c.name == spec.symbol)
            .ok_or(SHAPE)?;
        let key = &spec.symbol;
        if spec.name != format!("{namespace}.{key}")
            || spec
                .parameters
                .iter()
                .map(|p| p.core())
                .ne(cap.parameters.iter().copied())
            || spec.result.core() != cap.result
            || linked.calls.contains_key(&spec.name)
            || roots.contains(&spec.name)
        {
            return Err(SHAPE.into());
        }
        let capability = c::HostCapabilityId(id);
        let role = (capability, spec.name.as_str());
        let signature = match (cap.parameters.as_slice(), cap.result) {
            ([c::Type::UInt(c::UInt::U32)], c::Type::Str) => {
                producer = Some(role);
                "Std.U32 → Result Str"
            }
            ([c::Type::Str, c::Type::Str], c::Type::Unit) => {
                sink = Some(role);
                "Str → Str → Result Unit"
            }
            _ => return Err(SHAPE.into()),
        };
        if !provenance::generated_axiom(
            artifacts.lean_module.lines(),
            namespace,
            &format!("{krate}::{key}"),
            key,
            signature,
        ) {
            return Err(SHAPE.into());
        }
        linked.calls.insert(
            spec.name.clone(),
            Binding {
                capability,
                result: cap.result,
            },
        );
    }
    let producer = producer.ok_or(SHAPE)?;
    let sink = sink.ok_or(SHAPE)?;
    for (actual, original) in doc.functions.iter().zip(&witness.functions) {
        let public = |ty: &c::Type| {
            matches!(
                ty,
                c::Type::Bool | c::Type::Unit | c::Type::UInt(c::UInt::U32)
            )
        };
        if actual
            .parameters
            .iter()
            .map(|t| t.core())
            .ne(original.parameters.iter().copied())
            || actual.result.core() != original.result
            || !original.parameters.iter().all(public)
            || !public(&original.result)
            || !agrees(&actual.body, original, producer, sink)
        {
            return Err(BINDING.into());
        }
    }
    linked.capabilities = capabilities;
    let (program, declarations) =
        lower_document(&doc, roots, &mut linked, Features::StaticText, None)?;
    Ok(LinkedProgram {
        program,
        declarations,
        capabilities: linked.capabilities,
        targets,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn original_caller_checks_both_copy_chains_and_requires_the_sink() {
        use c::{HostCapabilityId, Operation, ValueId};
        let (produce, write) = (HostCapabilityId(0), HostCapabilityId(1));
        let inst = |n, operation| c::Instruction {
            result: ValueId(n),
            operation,
        };
        let original = c::Function {
            parameters: vec![c::Type::UInt(c::UInt::U32)],
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: vec![(ValueId(0), c::Type::UInt(c::UInt::U32))],
                instructions: vec![
                    inst(1, Operation::Literal(c::Value::Str("label".into()))),
                    inst(2, Operation::Copy(ValueId(0))),
                    inst(
                        3,
                        Operation::HostCall {
                            capability: produce,
                            arguments: vec![ValueId(2)],
                        },
                    ),
                    inst(4, Operation::Copy(ValueId(3))),
                    inst(
                        5,
                        Operation::HostCall {
                            capability: write,
                            arguments: vec![ValueId(1), ValueId(4)],
                        },
                    ),
                ],
                terminator: c::Terminator::Return(ValueId(5)),
            }],
        };
        assert_eq!(original_label(&original, produce, write), Some("label"));
        for (slot, op) in [
            (
                1,
                Operation::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 7,
                }),
            ),
            (3, Operation::Copy(ValueId(1))),
            (
                4,
                Operation::HostCall {
                    capability: write,
                    arguments: vec![ValueId(4), ValueId(1)],
                },
            ),
            (4, Operation::Literal(c::Value::Unit)),
        ] {
            let mut altered = original.clone();
            altered.blocks[0].instructions[slot].operation = op;
            assert!(original_label(&altered, produce, write).is_none());
        }
    }

    #[test]
    fn static_text_only_flows_to_the_second_argument_of_the_sink() {
        let input = json!([
            "bind",
            "str",
            ["call", "A.produce", [["param", 0]]],
            [
                "call",
                "A.write",
                [["str_literal", "é🦀\0".as_bytes()], ["local", 0]]
            ]
        ]);
        let check = |v: &Value| direct(v, "A.produce", "A.write", "é🦀\0");
        assert!(check(&input));
        assert!(!scalar(&input, 128));
        for (path, wrong) in [
            ("/2/1", json!("B.produce")),
            ("/2/2/0", json!(["literal", 1])),
            ("/3/1", json!("B.write")),
            ("/3/2/0/1", json!([0xff])),
            ("/3/2/1", json!(["str_literal", []])),
            ("/3", json!(["ret", ["local", 0]])),
        ] {
            let mut forged = input.clone();
            *forged.pointer_mut(path).unwrap() = wrong;
            assert!(!check(&forged), "{path}");
        }
    }
}
