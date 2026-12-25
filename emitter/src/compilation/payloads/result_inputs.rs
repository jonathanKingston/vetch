//! The public receiver lives in an invocation-scoped boundary. Retain a
//! fully checked owned Core match, with every source projection marked.
use super::*;
use c::{ResultArm, result_inputs::Entry};

pub(super) mod text_receiver;

pub struct Inputs(pub(in crate::compilation) Vec<Entry>);

pub fn compile(input: &[u8], spec: &[u8]) -> Result<Option<Inputs>> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    checked(source, profile, manifest, None)
}

pub struct AeneasInputs {
    receivers: Inputs,
    offsets: Option<super::super::offsets::Offsets>,
}

impl AeneasInputs {
    pub(in crate::compilation) fn into_receivers(self) -> Result<Inputs> {
        if self.offsets.is_some() {
            return Err("expected only direct Result receivers in this section".into());
        }
        Ok(self.receivers)
    }

    pub fn emit(&self) -> Result<(String, String)> {
        let Some(offsets) = &self.offsets else {
            return self.receivers.emit();
        };
        let module = backend_js::ClosedModule::new(c::PointerWidth::Bits64)
            .with_results(&self.receivers.0)
            .map_err(|e| e.to_string())?;
        offsets.finish(module, self.receivers.declarations()?)
    }
}

pub fn compile_aeneas(input: &[u8], spec: &[u8]) -> Result<AeneasInputs> {
    const INVALID: &str = "expected ordered scalar Rust Result roots";
    let mut manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars)
        || manifest.roots.len() != manifest.exports.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err(INVALID.into());
    }
    let crate::aeneas_core::result_inputs::Selected {
        source,
        layouts,
        receivers: plans,
        offsets,
    } = crate::aeneas_core::result_inputs::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let offsets = super::super::offsets::Offsets::split(&source, &mut manifest, offsets)?;
    let receivers = checked_matches(source, manifest, &layouts, plans)?;
    Ok(AeneasInputs { receivers, offsets })
}

fn checked_matches(
    source: l::Source,
    mut manifest: super::super::Manifest,
    layouts: &crate::aeneas_core::result_inputs::Layouts,
    plans: Vec<crate::aeneas_core::result_inputs::Plan>,
) -> Result<Inputs> {
    const INVALID: &str = "expected ordered scalar Rust Result roots";
    manifest.roots = super::result_roots(&manifest.roots)?;
    let profile = c::PointerWidth::Bits64;
    let Inputs(witnesses) = checked(source, profile, manifest, Some(layouts))?.ok_or(INVALID)?;
    if plans.len() != witnesses.len() {
        return Err(INVALID.into());
    }
    let mut entries = Vec::with_capacity(plans.len());
    for (plan, witness) in plans.into_iter().zip(witnesses) {
        let name = witness.core().exports()[0].name.clone();
        entries.push(Entry::with_records(
            name,
            plan.build(&witness)?,
            profile,
            &layouts.records,
        )?);
    }
    Ok(Inputs(entries))
}

/// The certificate order binds all original positions. Each family receives
/// only its own roots, renumbered together with their public aliases.
pub fn emit_mixed_reads(input: &[u8], spec: &[u8]) -> Result<(String, String)> {
    use crate::aeneas_core::result_inputs::mixed;
    use crate::compilation::{BoundarySpec, word_vectors};
    const ORDER: &str = "expected ordered independent Result and vector exports";
    let mut manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.roots.len() != manifest.exports.len()
    {
        return Err(ORDER.into());
    }
    super::result_roots(&manifest.roots)?;
    let mixed::Selection {
        source,
        layouts,
        receivers,
        vectors,
        indices,
    } = mixed::lower(input, &manifest.roots, manifest.source_artifacts.as_ref())?;
    let (order, indexed) =
        word_vectors::split_reads(&source, &mut manifest, &indices, vectors, ORDER)?;
    let matches = checked_matches(source, manifest, &layouts, receivers)?;
    let output = backend_js::ClosedModule::new(c::PointerWidth::Bits64)
        .with_results(&matches.0)
        .and_then(|module| module.with_vectors(&indexed.0))
        .and_then(|module| module.finish(&order))
        .map_err(|e| e.to_string())?;
    let mut declarations = matches.declarations()?;
    declarations.push_str(&indexed.declarations()?);
    Ok((output.source().to_owned(), declarations))
}

fn checked(
    source: l::Source,
    profile: c::PointerWidth,
    manifest: super::super::Manifest,
    layouts: Option<&crate::aeneas_core::result_inputs::Layouts>,
) -> Result<Option<Inputs>> {
    let Some(standard) = l::result_schema::identify(&source)? else {
        return Ok(None);
    };
    let t = &source.translated;
    if !t.fun_decls.iter().flatten().any(|d| {
        d.src == "Normal"
            && d.item_meta.is_local
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|n| manifest.roots.iter().any(|r| n == r))
            && d.signature["inputs"].as_array().is_some_and(|args| {
                args.iter()
                    .any(|arg| arg["Untagged"]["Adt"]["id"] == standard.def_id)
            })
    }) {
        return Ok(None);
    }
    if t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern) {
        return Err("Result receivers require an unhosted module".into());
    }
    let mut ctx = prepare(&source, &manifest, false)?;
    // Local to observed Results. Keep generic payload export and product
    // admission independent of this public receiver.
    ctx.numeric_results = true;
    let mut functions = vec![];
    for i in 0..manifest.roots.len() {
        let Some(&Work::Source(id)) = ctx.queue.get(i) else {
            return Err("invalid Result root".into());
        };
        let d = ctx.function(id)?;
        let f = flow::lower_observed_result(&mut ctx, d)
            .map_err(|e| format!("Result input {id}: {e}"))?;
        if ctx.queue.len() != manifest.roots.len() || !ctx.sums.is_empty() || !ctx.tuples.is_empty()
        {
            return Err("Result inputs require closed scalar bodies".into());
        }
        functions.push(f);
    }
    // Only flat, public, named products can participate. The nominal
    // mapping comes from the checked Result type and field projection.
    if ctx.nominal.len() != ctx.records.len() {
        return Err("Result inputs require closed scalar bodies".into());
    }
    if let Some(typed) = layouts
        && ctx.records != typed.records
    {
        return Err("Aeneas Result record layouts disagree with Rust".into());
    }
    for (&id, layout) in &ctx.nominal {
        let d = t
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or("missing Result record")?;
        if let Some(typed) = layouts {
            let local = local_name(ctx.source, &d.item_meta)?;
            if d.item_meta.name.len() != 2
                || typed.names.get(layout.0) != Some(&format!("{}.{local}", typed.namespace))
                || t.type_decls
                    .iter()
                    .flatten()
                    .filter(|ty| {
                        ty.item_meta.name.len() == 2
                            && local_name(ctx.source, &ty.item_meta).ok() == Some(local)
                    })
                    .count()
                    != 1
            {
                return Err("Aeneas Result record identity disagrees with Rust".into());
            }
        }
        if !d.item_meta.attr_info.public
            || d.def_id != id
            || d.kind["Struct"].as_array().is_none_or(|fields| {
                fields.len() != ctx.records[layout.0].fields.len()
                    || fields
                        .iter()
                        .any(|f| f["attr_info"]["public"] != true || f["is_positional"] != false)
            })
        {
            return Err("Result requires a public named record".into());
        }
    }
    let mut names = BTreeSet::new();
    let mut entries = vec![];
    for e in manifest.exports {
        let f = functions
            .get(e.function)
            .ok_or("export must refer to a selected root")?;
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&e.name) || !names.insert(e.name.clone()) {
            return Err("invalid Result input export".into());
        }
        let entry = Entry::with_records(e.name, f.clone(), profile, &ctx.records)?;
        // This receiver is only used by the owned-collection policy.
        if entry.layout().payload(ResultArm::Err) == Type::Unit {
            return Err("owned scalar Result does not admit a unit error".into());
        }
        entries.push(entry);
    }
    if entries.is_empty() {
        return Err("missing Result input export".into());
    }
    Ok(Some(Inputs(entries)))
}

pub(super) fn text(ty: Type) -> Result<&'static str> {
    match ty {
        WORD | Type::I32 | Type::F64 => Ok("number"),
        Type::Bool => Ok("boolean"),
        Type::Unit => Ok("undefined"),
        _ => Err("invalid scalar Result declaration".into()),
    }
}

pub(super) fn returned(ty: Type) -> Result<String> {
    match ty {
        Type::Result(layout) => Ok(format!(
            "{{ ok: {} }} | {{ err: {} }}",
            text(layout.payload(ResultArm::Ok))?,
            text(layout.payload(ResultArm::Err))?
        )),
        other => Ok(text(other)?.into()),
    }
}

impl Inputs {
    pub fn emit(&self) -> Result<(String, String)> {
        let module =
            backend_js::payloads::result_inputs::lower(&self.0).map_err(|e| e.to_string())?;
        Ok((module.source().to_owned(), self.declarations()?))
    }

    pub(in crate::compilation) fn declarations(&self) -> Result<String> {
        let mut declarations = String::new();
        for entry in &self.0 {
            let name = &entry.core().exports()[0].name;
            let arm_type = |arm| -> Result<String> {
                if let Some(record) = entry.record(arm) {
                    let fields = record
                        .fields
                        .iter()
                        .map(|f| {
                            Ok(format!(
                                "{}: {}",
                                serde_json::Value::String(f.name.clone()),
                                text(f.ty)?
                            ))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    Ok(format!("{{ {} }}", fields.join("; ")))
                } else if entry.layout().payload(arm) == Type::String {
                    Ok("string".into())
                } else {
                    Ok(text(entry.layout().payload(arm))?.into())
                }
            };
            let ok = arm_type(ResultArm::Ok)?;
            let err = arm_type(ResultArm::Err)?;
            let result = returned(entry.owned().ir().result)?;
            let mut args = format!("v: {{ ok: {ok} }} | {{ err: {err} }}");
            for (i, ty) in entry.core().functions()[0]
                .ir()
                .parameters
                .iter()
                .enumerate()
            {
                args.push_str(&format!(", p{i}: {}", text(*ty)?));
            }
            declarations.push_str(&format!("export function {name}({args}): {result};\n"));
        }
        Ok(declarations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::result_inputs::Observation;
    use c::{ExecutionError, FunctionId, Host, HostCapability, HostFailure, Value};
    fn word(n: u64) -> Value {
        Value::UInt {
            ty: c::UInt::U32,
            value: n,
        }
    }

    struct Script {
        ok: bool,
        payload: Value,
        reads: Vec<String>,
        stop: Option<usize>,
    }
    impl Host for Script {
        fn call(
            &mut self,
            cap: &HostCapability,
            args: &[Value],
        ) -> std::result::Result<Value, HostFailure> {
            assert!(args.is_empty());
            self.reads.push(cap.name.clone());
            if self.stop == Some(self.reads.len()) {
                return Err(HostFailure {
                    message: "token".into(),
                });
            }
            Ok(match cap.name.as_str() {
                "live_result_is_ok" => Value::Bool(self.ok),
                "live_result_ok" | "live_result_ok_field" if self.ok => self.payload.clone(),
                "live_result_err" | "live_result_err_field" if !self.ok => self.payload.clone(),
                _ => panic!("wrong-arm or unexpected host read"),
            })
        }
    }
    #[test]
    #[ignore = "requires extracted matches on record payloads"]
    fn record_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_RESULT_RECORDS").unwrap()).unwrap();
        let manifest=br#"{"roots":["point","failed"],"exports":[{"name":"point","function":0},{"name":"failed","function":1}],"boundary":"checked_rust_scalars"}"#;
        let live = compile(&source, manifest).unwrap().unwrap();
        assert_eq!(live.emit().unwrap(), live.emit().unwrap());
        for (i, entry) in live.0.iter().enumerate() {
            let (selected, other, field, ignored, output, name) = if i == 0 {
                (
                    ResultArm::Ok,
                    ResultArm::Err,
                    word(42),
                    Value::Bool(false),
                    word(0),
                    "live_result_ok_field",
                )
            } else {
                (
                    ResultArm::Err,
                    ResultArm::Ok,
                    Value::Bool(true),
                    word(8),
                    Value::Bool(false),
                    "live_result_err_field",
                )
            };
            let core = entry.core();
            assert_eq!(
                entry.effects(),
                [Observation::IsOk, Observation::RecordField(selected, i)]
            );
            let Type::Record(id) = entry.layout().payload(selected) else {
                panic!("missing product")
            };
            let record = entry.record(selected).unwrap();
            let run = |host: &mut Script| {
                core.execute_with_host(FunctionId(0), &[], 128, &mut core.record_storage(), host)
            };
            for (arm, payload, expected) in [
                (
                    selected,
                    Value::record(id, vec![word(42), Value::Bool(true)]),
                    field.clone(),
                ),
                (other, ignored, output),
            ] {
                let input = Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: payload.into(),
                };
                assert_eq!(entry.owned().execute(&[input]), Ok(expected.clone()));
                let mut host = Script {
                    ok: arm == ResultArm::Ok,
                    payload: field.clone(),
                    reads: vec![],
                    stop: None,
                };
                assert_eq!(run(&mut host), Ok(expected));
                let steps = if arm == selected {
                    vec!["live_result_is_ok", name]
                } else {
                    vec!["live_result_is_ok"]
                };
                assert_eq!(host.reads, steps);
                for stop in 1..=steps.len() {
                    host.reads.clear();
                    host.stop = Some(stop);
                    assert!(
                        matches!(run(&mut host),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                    );
                    assert_eq!(host.reads, steps[..stop]);
                }
            }
            let ir = entry.owned().ir();
            assert!(Entry::new("raw".into(), ir.clone(), core.profile()).is_err());
            let mut layouts = vec![record.clone(); id.0 + 1];
            for name in ["", "__proto__", "active"] {
                layouts[id.0].fields[0].name = name.into();
                assert!(
                    Entry::with_records("forged".into(), ir.clone(), core.profile(), &layouts)
                        .is_err()
                );
            }
            let mut forged = ir.clone();
            let at = &mut forged.blocks[i + 1].instructions;
            let c::Operation::RecordField { field, .. } = &mut at[1].operation else {
                panic!("missing projection")
            };
            *field = 99;
            assert!(
                Entry::with_records(
                    "forged".into(),
                    forged,
                    core.profile(),
                    std::slice::from_ref(record)
                )
                .is_err()
            );
        }
    }

    #[test]
    #[ignore = "requires extracted standard text Result receiver matches"]
    fn text_receiver_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_RESULT_TEXT").unwrap()).unwrap();
        let manifest=br#"{"roots":["present","missing"],"exports":[{"name":"present","function":0},{"name":"missing","function":1}],"boundary":"checked_rust_scalars"}"#;
        let live = compile(&source, manifest).unwrap().unwrap();
        assert_eq!(live.0.len(), 2);
        for (entry, text_arm, otherwise) in [
            (&live.0[0], ResultArm::Ok, 1),
            (&live.0[1], ResultArm::Err, 42),
        ] {
            let core = entry.core();
            assert_eq!(entry.layout().payload(text_arm), Type::String);
            let projection = if text_arm == ResultArm::Ok {
                ResultArm::Err
            } else {
                ResultArm::Ok
            };
            assert_eq!(
                entry.effects(),
                [Observation::IsOk, Observation::Field(projection)]
            );
            for (arm, payload, expected) in [
                (text_arm, Value::String("🦀".into()), word(otherwise)),
                (projection, word(0), word(0)),
                (projection, word(u32::MAX.into()), word(u32::MAX.into())),
            ] {
                let arg = Value::Result {
                    arm,
                    layout: entry.layout(),
                    payload: payload.clone().into(),
                };
                assert_eq!(entry.owned().execute(&[arg]), Ok(expected.clone()));
                let mut script = Script {
                    ok: arm == ResultArm::Ok,
                    payload,
                    reads: vec![],
                    stop: None,
                };
                let run = |host: &mut Script| {
                    core.execute_with_host(
                        FunctionId(0),
                        &[],
                        128,
                        &mut core.record_storage(),
                        host,
                    )
                };
                assert_eq!(run(&mut script), Ok(expected));
                let steps = script.reads.clone();
                assert_eq!(steps.len(), 1 + usize::from(arm == projection));
                for i in 1..=steps.len() {
                    script.reads.clear();
                    script.stop = Some(i);
                    assert!(
                        matches!(run(&mut script),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                    );
                    assert_eq!(script.reads, steps[..i]);
                }
            }
            let mut forged = entry.owned().ir().clone();
            let body = &mut forged.blocks[if text_arm == ResultArm::Ok { 1 } else { 2 }];
            let receiver = body.parameters[0].0;
            body.instructions.push(c::Instruction {
                result: Id(901),
                operation: Op::Copy(receiver),
            });
            assert!(Entry::new("read_text".into(), forged, core.profile()).is_err());
        }
    }

    #[test]
    #[ignore = "requires extracted signed record projections"]
    fn signed_record_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_RESULT_RECORDS").unwrap()).unwrap();
        let manifest=br#"{"roots":["signed","signed_error"],"exports":[{"name":"signed","function":0},{"name":"signed_error","function":1}],"boundary":"checked_rust_scalars"}"#;
        let live = compile(&source, manifest).unwrap().unwrap();
        for (entry, selected) in live.0.iter().zip([ResultArm::Ok, ResultArm::Err]) {
            let core = entry.core();
            assert_eq!(
                entry.effects(),
                [Observation::IsOk, Observation::RecordField(selected, 0)]
            );
            let Type::Record(id) = entry.layout().payload(selected) else {
                panic!("missing signed record")
            };
            let record = entry.record(selected).unwrap();
            assert_eq!(record.fields[0].ty, Type::I32);
            for arm in [ResultArm::Ok, ResultArm::Err] {
                for x in [i32::MIN, -1, 0, i32::MAX] {
                    let value = Value::I32(x);
                    let read = arm == selected;
                    let input = Value::Result {
                        layout: entry.layout(),
                        arm,
                        payload: std::sync::Arc::new(if read {
                            Value::record(id, vec![value.clone()])
                        } else {
                            word(9)
                        }),
                    };
                    let expected = Value::I32(if read { x } else { 0 });
                    assert_eq!(entry.owned().execute(&[input]), Ok(expected.clone()));
                    let mut host = Script {
                        ok: arm == ResultArm::Ok,
                        payload: value,
                        reads: vec![],
                        stop: None,
                    };
                    let run = |host: &mut Script| {
                        core.execute_with_host(
                            FunctionId(0),
                            &[],
                            128,
                            &mut core.record_storage(),
                            host,
                        )
                    };
                    assert_eq!(run(&mut host), Ok(expected));
                    assert_eq!(host.reads.len(), 1 + usize::from(read));
                    if read {
                        host.payload = word(9);
                        assert!(run(&mut host).is_err());
                    }
                }
            }
        }
    }

    #[test]
    #[ignore = "requires extracted Result-returning matches"]
    fn private_return_slots() {
        let source = std::fs::read(std::env::var_os("LLBC_RETURNED_RESULTS").unwrap()).unwrap();
        let manifest = br#"{"roots":["flip"],"exports":[{"name":"flip","function":0}],"boundary":"checked_rust_scalars"}"#;
        let live = compile(&source, manifest).unwrap().unwrap();
        let entry = &live.0[0];
        let core = entry.core();
        let public = core.exports()[0].function;
        assert_eq!(public, FunctionId(2));
        let Type::Result(layout) = entry.owned().ir().result else {
            panic!()
        };
        let functions = core
            .functions()
            .iter()
            .map(|f| f.ir().clone())
            .collect::<Vec<_>>();
        let validate = |fs, root| {
            c::CompilationUnit::validate_with_hosts(
                fs,
                vec![c::Export {
                    name: "flip".into(),
                    function: root,
                }],
                c::Boundary::CheckedRustScalars,
                core.profile(),
                core.records().to_vec(),
                vec![],
                core.host_capabilities().to_vec(),
            )
        };
        assert!(matches!(
            validate(functions.clone(), FunctionId(0)),
            Err(c::UnitError::ResultExport(FunctionId(0)))
        ));
        let mut flipped = functions;
        let c::Operation::Record { fields, .. } =
            &mut flipped[1].blocks[1].instructions[2].operation
        else {
            panic!()
        };
        fields.swap(0, 1);
        assert!(validate(flipped, public).is_err());
        for (arm, other, v) in [
            (ResultArm::Ok, ResultArm::Err, word(0)),
            (ResultArm::Ok, ResultArm::Err, word(u32::MAX.into())),
            (ResultArm::Err, ResultArm::Ok, Value::Bool(false)),
            (ResultArm::Err, ResultArm::Ok, Value::Bool(true)),
        ] {
            let owned = Value::Result {
                layout: entry.layout(),
                arm,
                payload: v.clone().into(),
            };
            assert_eq!(
                entry.owned().execute(&[owned]),
                Ok(Value::Result {
                    layout,
                    arm: other,
                    payload: v.clone().into()
                })
            );
            let mut script = Script {
                ok: arm == ResultArm::Ok,
                payload: v.clone(),
                reads: vec![],
                stop: None,
            };
            let run = |host: &mut Script| {
                core.execute_with_host(public, &[], 128, &mut core.record_storage(), host)
            };
            let Value::Record(rec) = run(&mut script).unwrap() else {
                panic!()
            };
            assert_eq!(script.reads.len(), 2);
            assert_eq!(rec.fields().len(), 2);
            for (slot, field) in [ResultArm::Ok, ResultArm::Err]
                .into_iter()
                .zip(rec.fields())
            {
                let Value::Option { value, .. } = field else {
                    panic!()
                };
                assert_eq!(value.as_deref(), (slot == other).then_some(&v));
            }
            for i in 1..=2 {
                script.reads.clear();
                script.stop = Some(i);
                assert!(
                    matches!(run(&mut script),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                );
                assert_eq!(script.reads.len(), i);
            }
        }
    }
    #[test]
    #[ignore = "requires extracted f64 Result payloads"]
    fn float_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_FLOAT_RESULTS").unwrap()).unwrap();
        let manifest=br#"{"roots":["select","recover"],"exports":[{"name":"select","function":0},{"name":"recover","function":1}],"boundary":"checked_rust_scalars"}"#;
        let live = compile(&source, manifest).unwrap().unwrap();
        assert_eq!(live.0.len(), 2);
        for (entry, selected) in [(&live.0[0], ResultArm::Ok), (&live.0[1], ResultArm::Err)] {
            let core = entry.core();
            assert_eq!(
                entry.effects(),
                [Observation::IsOk, Observation::Field(selected)]
            );
            for bits in [
                0,
                (-0.0f64).to_bits(),
                1,
                (-7.5f64).to_bits(),
                f64::MAX.to_bits(),
                f64::INFINITY.to_bits(),
                f64::NEG_INFINITY.to_bits(),
                0x7ff8_0000_0000_0042,
            ] {
                for arm in [ResultArm::Ok, ResultArm::Err] {
                    let read = selected == arm;
                    let field = if read { Value::F64(bits) } else { word(7) };
                    let fallback = Value::F64(if read { 42.0f64.to_bits() } else { bits });
                    let expected = Value::F64(bits);
                    let input = Value::Result {
                        layout: entry.layout(),
                        arm,
                        payload: field.clone().into(),
                    };
                    assert_eq!(
                        entry.owned().execute(&[input, fallback.clone()]),
                        Ok(expected.clone())
                    );
                    let mut host = Script {
                        ok: arm == ResultArm::Ok,
                        payload: field,
                        reads: vec![],
                        stop: None,
                    };
                    let run = |host: &mut Script| {
                        core.execute_with_host(
                            FunctionId(0),
                            std::slice::from_ref(&fallback),
                            128,
                            &mut core.record_storage(),
                            host,
                        )
                    };
                    assert_eq!(run(&mut host), Ok(expected));
                    let reads = host.reads.clone();
                    assert_eq!(reads.len(), 1 + usize::from(read));
                    if read {
                        host.payload = word(0);
                        assert!(run(&mut host).is_err());
                    }
                    for stop in 1..=reads.len() {
                        host.reads.clear();
                        host.stop = Some(stop);
                        assert!(
                            matches!(run(&mut host),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                        );
                        assert_eq!(host.reads, reads[..stop]);
                    }
                }
            }
        }
    }
    #[test]
    #[ignore = "requires signed Result extractions"]
    fn signed_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_SIGNED_RESULTS").unwrap()).unwrap();
        for (name, yes, no, tail) in [
            (
                "signed",
                (Value::I32(-9), -9, true),
                (word(7), -1, false),
                false,
            ),
            (
                "negative",
                (Value::Bool(true), i32::MIN, false),
                (Value::I32(i32::MAX), i32::MAX, true),
                false,
            ),
            (
                "both",
                (Value::I32(i32::MIN), i32::MIN, true),
                (Value::I32(-1), -1, true),
                false,
            ),
            (
                "fallback",
                (Value::I32(-7), -7, true),
                (Value::Bool(false), -2, false),
                true,
            ),
        ] {
            let spec=serde_json::to_vec(&serde_json::json!({"roots":[name],"exports":[{"name":name,"function":0}],"boundary":"checked_rust_scalars"})).unwrap();
            assert!(super::super::compile(&source, &spec).is_err());
            let inputs = compile(&source, &spec).unwrap().unwrap();
            let entry = &inputs.0[0];
            let args = if tail { vec![Value::I32(-2)] } else { vec![] };
            let core = entry.core();
            for (arm, (v, answer, observed)) in [(ResultArm::Ok, yes), (ResultArm::Err, no)] {
                let mut owned = vec![Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: v.clone().into(),
                }];
                owned.extend_from_slice(&args);
                assert_eq!(entry.owned().execute(&owned), Ok(Value::I32(answer)));
                assert_eq!(entry.effects().contains(&Observation::Field(arm)), observed);
                for cut in 0..=1 + usize::from(observed) {
                    let mut host = Script {
                        ok: arm == ResultArm::Ok,
                        payload: v.clone(),
                        reads: vec![],
                        stop: (cut != 0).then_some(cut),
                    };
                    let result = core.execute_with_host(
                        FunctionId(0),
                        &args,
                        100,
                        &mut core.record_storage(),
                        &mut host,
                    );
                    if cut == 0 {
                        assert_eq!(result, Ok(Value::I32(answer)));
                        assert_eq!(host.reads.len(), 1 + usize::from(observed));
                    } else {
                        assert!(
                            matches!(result,Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                        );
                        assert_eq!(host.reads.len(), cut);
                    }
                }
            }
        }
    }
    #[test]
    #[ignore = "requires the scalar Result input fixture"]
    fn owned_and_live() {
        let source = std::fs::read(std::env::var_os("LLBC_RESULT_INPUTS").unwrap()).unwrap();
        let manifest=br#"{"roots":["selected","error_flag","either","accepted"],"exports":[{"name":"selected","function":0},{"name":"error_flag","function":1},{"name":"either","function":2},{"name":"accepted","function":3}],"boundary":"checked_rust_scalars"}"#;
        assert_eq!(
            super::super::compile(&source, manifest).err().unwrap(),
            "ResultExport(FunctionId(0))"
        );
        let inputs = compile(&source, manifest).unwrap().unwrap();
        assert_eq!(inputs.emit().unwrap(), inputs.emit().unwrap());
        let cases = [
            [
                (word(19), word(19), true),
                (Value::Bool(false), word(3), false),
            ],
            [
                (word(19), Value::Bool(false), false),
                (Value::Bool(true), Value::Bool(true), true),
            ],
            [(word(19), word(19), true), (word(7), word(7), true)],
            [
                (Value::Bool(false), Value::Bool(false), true),
                (word(19), Value::Bool(true), false),
            ],
        ];
        for (entry, arms) in inputs.0.iter().zip(cases) {
            let core = entry.core();
            let run = |script: &mut Script| {
                core.execute_with_host(FunctionId(0), &[], 100, &mut core.record_storage(), script)
            };
            for (arm, (input, output, observed)) in
                [ResultArm::Ok, ResultArm::Err].into_iter().zip(arms)
            {
                let owned = Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: input.clone().into(),
                };
                assert_eq!(entry.owned().execute(&[owned]), Ok(output.clone()));
                assert_eq!(entry.effects().contains(&Observation::Field(arm)), observed);
                let mut script = Script {
                    ok: arm == ResultArm::Ok,
                    payload: input,
                    reads: vec![],
                    stop: None,
                };
                assert_eq!(run(&mut script), Ok(output));
                assert_eq!(script.reads.len(), 1 + usize::from(observed));
                assert_eq!(script.reads[0], "live_result_is_ok");
                for i in 1..=script.reads.len() {
                    script.reads.clear();
                    script.stop = Some(i);
                    assert!(
                        matches!(run(&mut script),Err(ExecutionError::HostFailure{error,..}) if error.message=="token")
                    );
                    assert_eq!(script.reads.len(), i);
                }
                if observed {
                    script.stop = None;
                    script.payload = Value::Unit;
                    assert!(matches!(
                        run(&mut script),
                        Err(ExecutionError::HostResultShape(_))
                    ));
                }
            }
            let mut forged = entry.owned().ir().clone();
            let c::Terminator::MatchResult { ok, err, .. } = &mut forged.blocks[0].terminator
            else {
                panic!()
            };
            std::mem::swap(ok, err);
            assert!(Entry::new("changed".into(), forged, core.profile()).is_err());
        }
    }

    #[test]
    #[ignore = "requires the extracted unit and scalar Result fixtures"]
    fn unit_arms_and_scalar_edges() {
        let source = std::fs::read(std::env::var_os("LLBC_UNIT_RESULTS").unwrap()).unwrap();
        let manifest = |names: &[&str]| {
            let exports = names
                .iter()
                .enumerate()
                .map(|(i, n)| json!({"name":n,"function":i}))
                .collect::<Vec<_>>();
            serde_json::to_vec(
                &json!({"roots":names,"exports":exports,"boundary":"checked_rust_scalars"}),
            )
            .unwrap()
        };
        let roots = manifest(&["check", "recover", "flag", "select"]);
        let live = compile(&source, &roots).unwrap().unwrap();
        assert_eq!(live.emit().unwrap(), live.emit().unwrap());
        let cases = [
            (vec![], Value::Unit, word(8), word(1), word(8)),
            (
                vec![Value::Bool(false)],
                Value::Unit,
                Value::Bool(true),
                Value::Bool(false),
                Value::Bool(true),
            ),
            (
                vec![word(6)],
                word(7),
                Value::Bool(false),
                word(13),
                word(6),
            ),
            (
                vec![word(2), word(5)],
                Value::Unit,
                Value::Bool(true),
                word(2),
                word(5),
            ),
        ];
        for (entry, (args, yes, no, left, right)) in live.0.iter().zip(cases) {
            let core = entry.core();
            for (arm, payload, expected) in
                [(ResultArm::Ok, yes, left), (ResultArm::Err, no, right)]
            {
                let mut params = vec![Value::Result {
                    layout: entry.layout(),
                    arm,
                    payload: payload.clone().into(),
                }];
                params.extend(args.clone());
                assert_eq!(entry.owned().execute(&params), Ok(expected.clone()));
                let mut script = Script {
                    ok: arm == ResultArm::Ok,
                    payload,
                    reads: vec![],
                    stop: None,
                };
                assert_eq!(
                    core.execute_with_host(
                        FunctionId(0),
                        &args,
                        128,
                        &mut core.record_storage(),
                        &mut script
                    ),
                    Ok(expected)
                );
                if entry.layout().payload(arm) == Type::Unit {
                    assert_eq!(script.reads, ["live_result_is_ok"]);
                }
            }
        }
        // A permutation is well typed here, but not the original forwarding.
        for success in [true, false] {
            let mut swapped = live.0[3].owned().ir().clone();
            let c::Terminator::MatchResult { ok, err, .. } = &mut swapped.blocks[0].terminator
            else {
                panic!()
            };
            let edge = if success { ok } else { err };
            edge.arguments.swap(1, 2);
            let profile = live.0[3].core().profile();
            swapped.clone().validate(profile).unwrap();
            assert!(Entry::new("swapped".into(), swapped, profile).is_err());
        }
        let output =
            super::super::compile(&source, &manifest(&["make", "invert", "mark"])).unwrap();
        for b in [true, false] {
            let args = [json!(b)];
            for (name, expected) in [
                (
                    "make",
                    if b {
                        json!({"ok":null})
                    } else {
                        json!({"err":3})
                    },
                ),
                (
                    "invert",
                    if b {
                        json!({"err":null})
                    } else {
                        json!({"ok":false})
                    },
                ),
                (
                    "mark",
                    if b {
                        json!({"ok":null})
                    } else {
                        json!({"err":null})
                    },
                ),
            ] {
                assert_eq!(output.observe(name, &args).unwrap(), Some(expected));
            }
        }
    }
}
