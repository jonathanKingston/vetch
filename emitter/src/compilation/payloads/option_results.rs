//! A scalar Option receiver feeding a private Result constructor.
//! Use the ordinary live Option source validator, including wildcard
//! projection suppression. Only a sealed wrapper can leave the unit.
use super::*;
use crate::{llbc_specialization, llbc_unit};
use c::result_packing::OptionEntry;

pub struct Inputs(Vec<OptionEntry>);

pub fn compile(input: &[u8], spec: &[u8]) -> Result<Option<Inputs>> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Options) {
        return Ok(None);
    }
    let (source, profile) = checked_llbc(input, &manifest)?;
    checked(input, manifest, source, profile)
}

/// Aeneas selects the Rust Result constructors and operands. Require the
/// corresponding Rust projection evidence before exposing a live receiver.
pub fn compile_aeneas(input: &[u8], spec: &[u8]) -> Result<Inputs> {
    const INVALID: &str = "expected a checked Aeneas Option to Result root";
    let mut manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Options) {
        return Err(INVALID.into());
    }
    let (source, plans) = crate::aeneas_core::option_results::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let artifacts = manifest.source_artifacts.take().ok_or(INVALID)?;
    manifest.roots = super::result_roots(&manifest.roots)?;
    let profile = c::PointerWidth::Bits64;
    let Inputs(witnesses) =
        checked(artifacts.llbc.as_bytes(), manifest, source, profile)?.ok_or(INVALID)?;
    if witnesses.len() != plans.len() {
        return Err(INVALID.into());
    }
    let mut entries = Vec::with_capacity(plans.len());
    for (witness, plan) in witnesses.into_iter().zip(plans) {
        let name = witness.core().exports()[0].name.clone();
        entries.push(OptionEntry::new(name, plan.build(&witness)?, profile)?);
    }
    Ok(Inputs(entries))
}

fn checked(
    input: &[u8],
    manifest: super::super::Manifest,
    source: l::Source,
    profile: c::PointerWidth,
) -> Result<Option<Inputs>> {
    let Some(standard) = l::result_schema::identify(&source)? else {
        return Ok(None);
    };
    if !source.translated.fun_decls.iter().flatten().any(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|name| manifest.roots.iter().any(|r| r == name))
            && d.signature["output"]["Untagged"]["Adt"]["id"] == standard.def_id
            && super::super::scalar_option_signature(&source, d)
    }) {
        return Ok(None);
    }
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
    {
        return Err("Option to Result requires an unhosted module".into());
    }
    // Enforce the same unique public roots and local cleanup policy
    // as the other Result boundary before any private lowering.
    let ctx = prepare(&source, &manifest, false)?;
    for work in &ctx.queue {
        let Work::Source(id) = *work else {
            return Err("expected direct Option root".into());
        };
        let d = ctx.function(id)?;
        let body = &d.body["Structured"];
        admission::check(&source, &body["body"], &body["locals"]["locals"])?;
    }
    let source = llbc_specialization::prepare(source, input, &manifest.roots)?;
    let (program, hosts, _) = llbc_unit::lower_options(&source, &manifest.roots, profile, &[])?;
    if !hosts.is_empty()
        || !program.records.is_empty()
        || !program.enums.is_empty()
        || program.functions.len() != manifest.roots.len()
        || manifest.exports.len() != manifest.roots.len()
    {
        return Err("Option to Result requires closed scalar roots".into());
    }
    let mut names = BTreeSet::new();
    let mut roots = vec![];
    for (index, (export, ir)) in manifest
        .exports
        .into_iter()
        .zip(program.functions)
        .enumerate()
    {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
        if export.function != index
            || !backend_js::is_binding_name(&export.name)
            || !names.insert(export.name.clone())
        {
            return Err("invalid Option to Result export".into());
        }
        roots.push(OptionEntry::new(export.name, ir, profile)?);
    }
    Ok(Some(Inputs(roots)))
}

impl Inputs {
    pub fn emit(&self) -> Result<(String, String)> {
        let module = backend_js::payloads::result_inputs::lower_option_results(&self.0)
            .map_err(|e| e.to_string())?;
        let mut types = String::new();
        for root in &self.0 {
            let unit = root.core();
            let name = &unit.exports()[0].name;
            let ir = unit.functions()[0].ir();
            let [Type::Option(payload), tail @ ..] = ir.parameters.as_slice() else {
                return Err("expected Option parameter".into());
            };
            let primitive = result_inputs::text(payload.ty())?;
            let mut args = format!("v: null | {{ value: {primitive} }}");
            for (i, &ty) in tail.iter().enumerate() {
                args.push_str(&format!(", p{i}: {}", result_inputs::text(ty)?));
            }
            let out = result_inputs::returned(ir.result)?;
            types.push_str(&format!("export function {name}({args}): {out};\n"));
        }
        Ok((module.source().to_owned(), types))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use c::{OptionPayload, ResultArm, UInt, Value};
    #[test]
    #[ignore = "requires the extracted Option to Result fixture"]
    fn live_option_returns() {
        let source = std::fs::read(std::env::var_os("LLBC_OPTION_RESULTS").unwrap()).unwrap();
        let spec=br#"{"roots":["wrap","reject","presence"],"exports":[{"name":"wrap","function":0},{"name":"reject","function":1},{"name":"presence","function":2}],"boundary":"checked_rust_options"}"#;
        let unit = compile(&source, spec).unwrap().unwrap();
        assert_eq!(unit.emit().unwrap(), unit.emit().unwrap());
        assert_eq!(unit.0.len(), 3);
        let word = |x| Value::UInt {
            ty: UInt::U32,
            value: x,
        };
        for (index, elem) in [word(0), Value::Bool(false), word(42)]
            .into_iter()
            .enumerate()
        {
            let core = unit.0[index].core();
            let public = core.exports()[0].function;
            let ir = core.functions()[0].ir();
            let Type::Option(payload) = ir.parameters[0] else {
                panic!()
            };
            let Type::Result(layout) = ir.result else {
                panic!()
            };
            assert_eq!(core.boundary(), c::Boundary::CheckedRustOptions);
            assert!(core.host_capabilities().is_empty());
            for present in [false, true] {
                let mut args = vec![Value::Option {
                    payload,
                    value: present.then(|| elem.clone().into()),
                }];
                if index == 1 {
                    args.push(word(9));
                }
                let (arm, v) = match (index, present) {
                    (0, true) => (ResultArm::Ok, word(0)),
                    (0, false) | (1, true) => (ResultArm::Err, Value::Bool(false)),
                    (1, false) => (ResultArm::Ok, word(9)),
                    (2, true) => (ResultArm::Ok, Value::Bool(false)),
                    (2, false) => (ResultArm::Err, word(0)),
                    _ => unreachable!(),
                };
                assert_eq!(
                    core.execute(c::FunctionId(0), &args, 128),
                    Ok(Value::Result {
                        layout,
                        arm,
                        payload: v.clone().into()
                    })
                );
                let Value::Record(rec) = core.execute(public, &args, 128).unwrap() else {
                    panic!()
                };
                assert_eq!(rec.fields().len(), 2);
                for (slot, field) in [ResultArm::Ok, ResultArm::Err]
                    .into_iter()
                    .zip(rec.fields())
                {
                    let Value::Option { value, .. } = field else {
                        panic!()
                    };
                    assert_eq!(value.as_deref(), (slot == arm).then_some(&v));
                }
                args[0] = Value::Option {
                    payload: OptionPayload::I32,
                    value: None,
                };
                assert!(core.execute(public, &args, 128).is_err());
            }
            let mut forged = ir.clone();
            forged.blocks[0].instructions.push(c::Instruction {
                result: c::ValueId(999),
                operation: c::Operation::Call {
                    function: public,
                    arguments: vec![],
                },
            });
            assert!(OptionEntry::new("bad".into(), forged, core.profile()).is_err());
        }
    }
}
