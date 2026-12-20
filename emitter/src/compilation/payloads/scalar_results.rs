//! Pack private Rust Result values using the same typed elimination and
//! public Oxc payload boundary as LLBC. No host imports or live inputs.
use super::*;
use crate::aeneas_core::scalar_results;
use c::{FunctionId, RecordId, result_packing};

pub fn compile_aeneas(input: &[u8], spec: &[u8]) -> Result<Unit> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars)
        || manifest.source_artifacts.is_some()
        || manifest.exports.len() != manifest.roots.len()
    {
        return Err("expected a closed scalar Result manifest".into());
    }
    let lowered = scalar_results::lower(input, &manifest.roots)?;
    finish(manifest, lowered, BTreeMap::new())
}

pub(super) fn finish(
    manifest: super::super::Manifest,
    lowered: scalar_results::Lowered,
    mut sums: BTreeMap<RecordId, Sum>,
) -> Result<Unit> {
    let scalar_results::Lowered {
        inner_pack,
        mut records,
        mut functions,
        observers,
    } = lowered;
    let mut packers = Vec::new();
    // Use the same typed two-slot elimination as the LLBC nested
    // Result path. No synthetic helper may shadow a source declaration.
    if let Some(function) = inner_pack {
        let layout = scalar_results::inner_layout();
        let record = RecordId(records.len());
        if function.0 != functions.len() {
            return Err("invalid nested Result packing order".into());
        }
        records.push(c::RecordLayout {
            fields: result_packing::fields(layout)?,
        });
        sums.insert(record, Sum::Result);
        functions.push(result_packing::pack(layout, record)?);
        packers.push((layout, function, record));
    }
    let mut exports = vec![];
    for (i, e) in manifest.exports.into_iter().enumerate() {
        if e.function != i {
            return Err("expected positional scalar Result exports".into());
        }
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        let Type::Result(layout) = functions[i].result else {
            // A checked scalar already has the public ABI. It must not
            // acquire a payload wrapper or affect any later root index.
            if !observers.contains(&i) && crate::aeneas_core::offset::role(&functions[i]).is_none()
            {
                return Err("expected scalar Result or checked offset".into());
            }
            exports.push(c::Export {
                name: e.name,
                function: FunctionId(i),
            });
            continue;
        };
        let (packer, record) =
            if let Some(&(_, id, rec)) = packers.iter().find(|(l, _, _)| *l == layout) {
                (id, rec)
            } else {
                let record = RecordId(records.len());
                let packer = FunctionId(functions.len());
                records.push(c::RecordLayout {
                    fields: result_packing::fields(layout)?,
                });
                sums.insert(record, Sum::Result);
                functions.push(result_packing::pack(layout, record)?);
                packers.push((layout, packer, record));
                (packer, record)
            };
        exports.push(c::Export {
            name: e.name,
            function: FunctionId(functions.len()),
        });
        functions.push(result_packing::wrapper(
            functions[i].parameters.clone(),
            FunctionId(i),
            packer,
            record,
        ));
    }
    admission::acyclic(&functions)?;
    let core = c::CompilationUnit::validate_with_hosts(
        functions,
        exports,
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        records,
        vec![],
        vec![],
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit { core, sums };
    unit.check_boundary(false)?;
    Ok(unit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::{ExecutionError::Trap, ResultArm, UInt, Value};

    #[test]
    fn match_uses_only_the_taken_payload_and_keeps_callee_failures() {
        let producer = |op: &str, tag: &str| {
            json!([
                "bind",
                "u32",
                [op, ["param", 0], ["param", 1]],
                ["ret", [tag, "u32", ["local", 0]]]
            ])
        };
        let doc = json!({"aeneas_scalar_results":{"version":1,"functions":[{
            "name":"Case.read","parameters":["u32","u32"],"result":"u32",
            "body":["bind",{"result":["u32","u32"]},["call","Case.source",[["param",0],["param",1]]],
                ["match_result",["local",0],["branch",["equal",["local",1],["literal",7]],
                    ["ret",["literal",91]],["ret",["local",1]]],
                    ["add",["local",1],["literal",3]]]]
        },{
            "name":"Case.source","parameters":["u32","u32"],"result":{"result":["u32","u32"]},
            "body":["branch",["less",["param",0],["param",1]],producer("add","result_ok"),producer("sub","result_err")]
        }]}});
        let spec=br#"{"roots":["Case.read"],"exports":[{"name":"read","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_aeneas(doc.to_string().as_bytes(), spec).unwrap();
        assert_eq!(unit.core.exports().len(), 1);
        let word = |value| Value::UInt {
            ty: UInt::U32,
            value,
        };
        let run = |a, b| {
            unit.core
                .execute(unit.core.exports()[0].function, &[word(a), word(b)], 128)
        };
        let max = u64::from(u32::MAX);
        assert_eq!(run(1, 6), Ok(word(91)));
        assert_eq!(run(0, max), Ok(word(max)));
        assert_eq!(run(8, 1), Ok(word(10)));
        assert_eq!(run(1, max), Err(Trap(c::Trap::Overflow)));
        assert_eq!(run(max, 0), Err(Trap(c::Trap::Overflow)));
    }

    #[test]
    fn residual_short_circuits_later_calls_and_success_keeps_prior_payloads() {
        let step = |i: usize, name: &str, args: serde_json::Value, next: serde_json::Value| {
            json!(["bind", {"result":["u32","u32"]}, ["call", name, args],
                ["match_result", ["local",i], next, ["ret",["result_err","u32",["local",i+1]]]]])
        };
        let finish = json!([
            "bind",
            "u32",
            ["sub", ["local", 3], ["local", 1]],
            ["ret", ["result_ok", "u32", ["local", 4]]]
        ]);
        let second = step(2, "M.sum", json!([["local", 1], ["param", 2]]), finish);
        let body = step(0, "M.compare", json!([["param", 1], ["param", 0]]), second);
        let producer = |name: &str, op: &str| {
            json!({"name":name,"parameters":["u32","u32"],"result":{"result":["u32","u32"]},
                "body":["branch",["less",["param",0],["param",1]],
                    ["bind","u32",["sub",["param",1],["param",0]],["ret",["result_err","u32",["local",0]]]],
                    ["bind","u32",[op,["param",0],["param",1]],["ret",["result_ok","u32",["local",0]]]]]})
        };
        let mut doc = json!({"aeneas_scalar_results":{"version":1,"functions":[{
            "name":"M.compute","parameters":["u32","u32","u32"],"result":{"result":["u32","u32"]},"body":body
        },producer("M.compare","sub"),producer("M.sum","add")]}});
        let spec = br#"{"roots":["M.compute"],"exports":[{"name":"compute","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_aeneas(doc.to_string().as_bytes(), spec).unwrap();
        let word = |value| Value::UInt {
            ty: UInt::U32,
            value,
        };
        let run = |a, b, c| {
            unit.core
                .execute(FunctionId(0), &[word(a), word(b), word(c)], 256)
        };
        let returned = |arm, n| {
            Ok(Value::Result {
                layout: c::ResultType::new(
                    c::ResultPayload::Value(c::OptionPayload::UInt(UInt::U32)),
                    c::ResultPayload::Value(c::OptionPayload::UInt(UInt::U32)),
                ),
                arm,
                payload: word(n).into(),
            })
        };
        let max = u64::from(u32::MAX);
        // M.sum(max, 1) would overflow if it ran after the first error.
        assert_eq!(run(max, 0, 1), returned(ResultArm::Err, max));
        assert_eq!(run(4, 7, 8), returned(ResultArm::Err, 5));
        assert_eq!(run(4, 7, 2), returned(ResultArm::Ok, 2));
        assert_eq!(run(0, max, 1), Err(Trap(c::Trap::Overflow)));
        doc["aeneas_scalar_results"]["functions"]
            .as_array_mut()
            .unwrap()
            .swap(1, 2);
        assert!(compile_aeneas(doc.to_string().as_bytes(), spec).is_err());
    }

    #[test]
    fn nested_word_results_distinguish_both_errors_and_callee_traps() {
        // Use a different producer, comparison value and flag from the Rust fixture.
        let word_result = json!({"result":["u32","u32"]});
        let inner = json!({"result":["u32","bool"]});
        let doc = json!({"aeneas_scalar_results":{"version":1,"functions":[{
            "name":"Other.probe","parameters":["u32","u32"],"result":{"result":[inner,"u32"]},
            "body":["bind",word_result,["call","Other.sum",[["param",0],["param",1]]],
                ["match_result",["local",0],
                    ["branch",["equal",["local",1],["literal",11]],
                        ["ret",["result_ok","u32",["result_err","u32",["boolean",false]]]],
                        ["ret",["result_ok","u32",["result_ok","bool",["local",1]]]]],
                    ["ret",["result_err",inner,["local",1]]]]]
        },{
            "name":"Other.sum","parameters":["u32","u32"],"result":word_result,
            "body":["branch",["less",["param",0],["param",1]],
                ["bind","u32",["sub",["param",1],["param",0]],["ret",["result_err","u32",["local",0]]]],
                ["bind","u32",["add",["param",0],["param",1]],["ret",["result_ok","u32",["local",0]]]]]
        }]}});
        let spec=br#"{"roots":["Other.probe"],"exports":[{"name":"probe","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_aeneas(doc.to_string().as_bytes(), spec).unwrap();
        assert_eq!(unit.core.exports().len(), 1);
        let word = |value| Value::UInt {
            ty: UInt::U32,
            value,
        };
        let run = |a, b| unit.core.execute(FunctionId(0), &[word(a), word(b)], 256);
        let slot = |payload, v: Option<Value>| Value::Option {
            payload,
            value: v.map(Into::into),
        };
        let uint = c::OptionPayload::UInt(UInt::U32);
        let packed = |n, flag| {
            Value::record(
                RecordId(0),
                vec![slot(uint, n), slot(c::OptionPayload::Bool, flag)],
            )
        };
        let returned = |arm, v: Value| {
            Ok(Value::Result {
                layout: c::ResultType::new(
                    c::ResultPayload::Value(c::OptionPayload::Record(RecordId(0))),
                    c::ResultPayload::Value(uint),
                ),
                arm,
                payload: v.into(),
            })
        };
        assert_eq!(run(1, 12), returned(ResultArm::Err, word(11)));
        assert_eq!(
            run(9, 2),
            returned(ResultArm::Ok, packed(None, Some(Value::Bool(false))))
        );
        assert_eq!(
            run(7, 2),
            returned(ResultArm::Ok, packed(Some(word(9)), None))
        );
        assert_eq!(run(u64::from(u32::MAX), 1), Err(Trap(c::Trap::Overflow)));
    }

    #[test]
    fn arithmetic_traps_before_returning_data_only_in_the_selected_arm() {
        let branch = |op: &str, tag: &str| {
            json!([
                "bind",
                "u32",
                [op, ["param", 0], ["param", 1]],
                ["ret", [tag, "u32", ["local", 0]]]
            ])
        };
        let doc = json!({"aeneas_scalar_results":{"version":1,"functions":[{
            "name":"Example.f","parameters":["u32","u32"],"result":{"result":["u32","u32"]},
            "body":["branch",["less",["param",0],["param",1]],branch("add","result_ok"),branch("sub","result_err")]
        }]}});
        let spec=br#"{"roots":["Example.f"],"exports":[{"name":"f","function":0}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_aeneas(doc.to_string().as_bytes(), spec).unwrap();
        assert!(unit.core.host_capabilities().is_empty());
        let public = unit.core.exports()[0].function;
        let word = |value| Value::UInt {
            ty: UInt::U32,
            value,
        };
        for (a, b, arm, n) in [
            (1, 3, ResultArm::Ok, 4),
            (u32::MAX as u64, 1, ResultArm::Err, u32::MAX as u64 - 1),
            (7, 7, ResultArm::Err, 0),
        ] {
            let args = [word(a), word(b)];
            assert_eq!(
                unit.core.execute(FunctionId(0), &args, 128),
                Ok(Value::Result {
                    layout: c::ResultType::new(
                        c::ResultPayload::Value(c::OptionPayload::UInt(UInt::U32)),
                        c::ResultPayload::Value(c::OptionPayload::UInt(UInt::U32))
                    ),
                    arm,
                    payload: word(n).into()
                })
            );
            let Value::Record(slots) = unit.core.execute(public, &args, 128).unwrap() else {
                panic!()
            };
            assert_eq!(slots.fields().len(), 2);
            for (slot, tag) in slots.fields().iter().zip([ResultArm::Ok, ResultArm::Err]) {
                let Value::Option { value, .. } = slot else {
                    panic!()
                };
                assert_eq!(value.as_deref(), (tag == arm).then_some(&word(n)));
            }
        }
        let overflow = [word(1), word(u32::MAX as u64)];
        for id in [FunctionId(0), public] {
            assert_eq!(
                unit.core.execute(id, &overflow, 128),
                Err(Trap(c::Trap::Overflow))
            );
        }
    }
}
