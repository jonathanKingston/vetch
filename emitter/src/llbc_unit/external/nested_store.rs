//! Direct u32 store through a sequence of live product projections.
//! The value is copied first. Never reuse a guard observation as a child.
use super::{Effects, Result, U32, c, consumed_source, external_core, host, l, params};
use crate::scalar_core::{dispatch_prefix::nominals, readonly_host_leaf};
use serde_json::{Value, json};
use std::collections::BTreeSet;

const BAD: &str = "expected a checked nested u32 store";
const FIELD: &str = "invalid nested store projection";

pub(in crate::llbc_unit) struct Plan {
    pub(super) record: l::Id,
    pub(super) path: Vec<usize>,
}

pub(in crate::llbc_unit) fn candidate(d: &l::Declaration, sig: &l::Signature) -> bool {
    let [arg, word] = sig.inputs.as_slice() else {
        return false;
    };
    let steps = &d.body["Structured"]["body"]["statements"];
    matches!(arg.get(), l::Type::Ref(_, _, l::Mutability::Mut))
        && crate::scalar_core::ty(word.get()) == Ok(U32)
        && crate::scalar_core::ty(sig.output.get()) == Ok(c::Type::Unit)
        && steps.as_array().is_some_and(|s| s.len() == 9)
        && steps[3]["kind"]["Assign"][0]["kind"]["Projection"][0]["kind"]["Projection"][1]
            .get("Field")
            .is_some()
}

fn local(id: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":ty})
}

pub(in crate::llbc_unit) fn check(source: &l::Source, d: &l::Declaration) -> Result<Plan> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    let [ret, arg, _, _] = slots.as_slice() else {
        return Err(BAD.into());
    };
    let raw = &arg["ty"];
    let nominal = &raw["Untagged"]["Ref"][1];
    let (owner, _) = nominals::product(source, nominal)?;
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let input = json!({"Untagged":{"Ref":[{"Var":{"Free":0}},nominal,"Mut"]}});
    let result = &ret["ty"];
    nominals::unit(source, result)?;
    if !std::ptr::eq(d, nominals::function(source, d.def_id)?)
        || !d.item_meta.attr_info.public
        || !nominals::closed_local(d)
        || d.src != "Normal"
        || d.item_meta.name.len() != 2
        || d.item_meta.name[0].ident() != Some(source.translated.crate_name.as_str())
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(true))
        || d.signature != nominals::signature(&[&input, &word], result)
        || *raw != json!({"Untagged":{"Ref":[{"Body":1},nominal,"Mut"]}})
        || d.body.as_object().is_none_or(|v| v.len() != 1)
        || b["locals"]["arg_count"] != 2
        || b["bound_body_regions"] != 2
        || !slots.iter().enumerate().all(|(i, v)| {
            v["index"] == i
                && v["mutable"] == (i == 0 || i == 3)
                && v["borrowck_constraints"] == json!([])
                && v["drop_flag_for"].is_null()
                && (i < 2 || v["ty"] == word)
        })
    {
        return Err(BAD.into());
    }
    let steps = b["body"]["statements"].as_array().ok_or(BAD)?;
    let mut seen = BTreeSet::new();
    let base = json!({"kind":{"Projection":[local(1,raw),"Deref"]},"ty":nominal});
    let dest = &steps.get(3).ok_or(BAD)?["kind"]["Assign"][0];
    let temp = local(3, &word);
    let copy = readonly_host_leaf::copy_u32(source)?;
    let expected = [
        json!({"StorageLive":0}),
        json!({"StorageLive":3}),
        json!({"Assign":[temp,{"Use":[{"Copy":[local(2,&word),copy]},"Yes"]}]}),
        json!({"Assign":[dest,{"Use":[{"Move":temp},"Yes"]}]}),
        json!({"StorageDead":3}),
        json!({"Assign":[local(0,result),{"Aggregate":[{"Adt":[result["Untagged"]["Adt"],null,null]},[]]}]}),
        json!({"StorageDead":2}),
        json!({"StorageDead":1}),
        json!("Return"),
    ];
    if !b["body"]["id"].is_u64()
        || steps.len() != expected.len()
        || !steps
            .iter()
            .zip(expected)
            .all(|(s, k)| s["kind"] == k && s["id"].as_u64().is_some_and(|n| seen.insert(n)))
    {
        return Err(BAD.into());
    }
    let path = consumed_source::field_path(source, &base, dest).map_err(|_| FIELD)?;
    if path.len() < 2 || dest["ty"] != word {
        return Err(FIELD.into());
    }
    Ok(Plan {
        record: owner.def_id,
        path,
    })
}

pub(super) fn lower(
    plan: &Plan,
    root: c::RecordId,
    records: &[c::RecordLayout],
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let parameters = vec![external_core::drain_root_type(root), U32];
    let mut instructions = vec![];
    let mut record = root;
    let mut parent = 0;
    let (&last, path) = plan.path.split_last().ok_or(FIELD)?;
    let access = c::RecordAccess::ReadWrite;
    for &field in path {
        let c::Type::Record(child) = records
            .get(record.0)
            .and_then(|r| r.fields.get(field))
            .ok_or(FIELD)?
            .ty
        else {
            return Err(FIELD.into());
        };
        let id = instructions.len() + 2;
        let cap = effects.add(
            &format!("child_{id}"),
            c::ExternalEffect::CaptureRecord {
                record,
                field,
                parent_access: access,
                access,
            },
            &[external_core::drain_root_type(record)],
            external_core::drain_root_type(child),
        );
        instructions.push(host(id, cap, &[parent]));
        record = child;
        parent = id;
    }
    let write = effects.add(
        "store",
        c::ExternalEffect::WriteDataField {
            record,
            field: last,
        },
        &[external_core::drain_root_type(record), U32],
        c::Type::Unit,
    );
    let result = instructions.len() + 2;
    instructions.push(host(result, write, &[parent, 1]));
    Ok(c::Function {
        parameters: parameters.clone(),
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: params(0, &parameters),
            instructions,
            terminator: c::Terminator::Return(c::ValueId(result)),
        }],
    })
}

#[cfg(test)]
mod tests {
    use core_ir::{self as c, ExternalEffect as E, Value as V};
    struct Calls<'a> {
        kinds: &'a [c::HostCapability],
        roles: &'a c::ExternalAbi,
        calls: Vec<(u64, usize, Option<V>)>,
        cut: usize,
    }
    impl c::Host for Calls<'_> {
        fn call(&mut self, cap: &c::HostCapability, values: &[V]) -> Result<V, c::HostFailure> {
            let id = c::HostCapabilityId(self.kinds.iter().position(|v| v == cap).unwrap());
            let V::External(h) = &values[0] else { panic!() };
            let (field, ret) = match self.roles.effect(id).unwrap() {
                E::CaptureRecord {
                    field,
                    parent_access: c::RecordAccess::ReadWrite,
                    access: c::RecordAccess::ReadWrite,
                    ..
                } => {
                    let c::Type::External(ty) = cap.result else {
                        panic!()
                    };
                    (
                        field,
                        V::External(c::ExternalHandle::new(ty, h.token() + 1)),
                    )
                }
                E::WriteDataField { field, .. } => (field, V::Unit),
                _ => panic!("wrong authority"),
            };
            self.calls.push((h.token(), field, values.get(1).cloned()));
            if self.calls.len() == self.cut {
                return Err(c::HostFailure {
                    message: "fault".into(),
                });
            }
            Ok(ret)
        }
    }
    #[test]
    #[ignore = "requires fresh nested store extraction"]
    fn checked_nested_store() {
        let data = std::fs::read(std::env::var_os("LLBC_NESTED_FIELDS").unwrap()).unwrap();
        for (name, depth) in [("write", 1), ("deep", 2)] {
            let spec=serde_json::to_vec(&serde_json::json!({"roots":[name],"exports":[{"name":name,"function":0}],"boundary":"checked_rust_scalars"})).unwrap();
            let (unit, _) = crate::compilation::compile_standalone_external(&data, &spec).unwrap();
            let root = c::FunctionId(0);
            let c::Type::External(ty) = unit.signature(root).unwrap().0[0] else {
                panic!()
            };
            let abi = unit.external_abi().unwrap();
            let number = V::UInt {
                ty: c::UInt::U32,
                value: 4294967295,
            };
            let mut expected = vec![(20, depth - 1, None)];
            if depth == 2 {
                expected.push((21, 0, None));
            }
            expected.push((20 + depth as u64, 0, Some(number.clone())));
            for cut in 0..=depth + 1 {
                let mut host = Calls {
                    kinds: unit.host_capabilities(),
                    roles: abi,
                    calls: vec![],
                    cut,
                };
                let args = [V::External(c::ExternalHandle::new(ty, 20)), number.clone()];
                let result =
                    unit.execute_with_host(root, &args, 200, &mut unit.record_storage(), &mut host);
                if cut == 0 {
                    assert_eq!(result, Ok(V::Unit));
                    assert_eq!(host.calls, expected);
                } else {
                    assert!(
                        matches!(result,Err(c::ExecutionError::HostFailure{error,..}) if error.message=="fault")
                    );
                    assert_eq!(host.calls, &expected[..cut]);
                }
            }
            let mut forged = abi.clone();
            let E::CaptureRecord { parent_access, .. } = &mut forged.capabilities[0].effect else {
                panic!()
            };
            *parent_access = c::RecordAccess::ReadOnly;
            assert!(matches!(
                c::CompilationUnit::validate_with_external_hosts(
                    unit.functions().iter().map(|f| f.ir().clone()).collect(),
                    unit.exports().to_vec(),
                    unit.profile(),
                    unit.records().to_vec(),
                    unit.enums().to_vec(),
                    unit.host_capabilities().to_vec(),
                    forged
                ),
                Err(c::UnitError::External(_))
            ));
        }
    }
}
