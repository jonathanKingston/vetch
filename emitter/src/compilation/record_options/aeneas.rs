//! Independently check the Rust caller's observation before lowering the
//! functional program to JavaScript. Neither private product results nor
//! ordinary scalar documents can enter this path.
use crate::{aeneas_core, compilation as unit};
use core_ir::{
    self as c, Function, Operation as Op, Terminator as End, ValueId,
    record_options::{Checked, Role},
};
use serde_json::json;
use std::collections::BTreeMap;

const BAD: &str = "Aeneas optional record disagrees with the checked Rust caller";

// Follow only scalar SSA copies. Scalar inputs are checked once at entry.
// No call, conversion or second observation can be hidden in this prefix.
fn copies(origins: &mut BTreeMap<ValueId, usize>, instructions: &[c::Instruction]) -> Option<()> {
    for i in instructions {
        let Op::Copy(source) = i.operation else {
            return None;
        };
        let position = *origins.get(&source)?;
        origins.insert(i.result, position);
    }
    Some(())
}

// The two frontends may use different block IDs and captured copies.
// Return the input controlling presence only for Some(record(args...))
// in declaration order on true and None on false.
fn condition(ir: &Function, id: c::RecordId) -> Option<usize> {
    let [entry, _, _] = ir.blocks.as_slice() else {
        return None;
    };
    let End::Branch { condition, yes, no } = &entry.terminator else {
        return None;
    };
    if !matches!((yes.target.0, no.target.0), (1, 2) | (2, 1)) {
        return None;
    }
    let mut inputs: BTreeMap<_, _> = entry
        .parameters
        .iter()
        .enumerate()
        .map(|(i, (v, _))| (*v, i))
        .collect();
    copies(&mut inputs, &entry.instructions)?;
    let absent = ir.blocks.get(no.target.0)?;
    let [none] = absent.instructions.as_slice() else {
        return None;
    };
    if !matches!(none.operation, Op::OptionalRecordNone(r) if r == id)
        || !matches!(absent.terminator,End::Return(v) if v==none.result)
    {
        return None;
    }
    let present = ir.blocks.get(yes.target.0)?;
    let [prefix @ .., row, wrapped] = present.instructions.as_slice() else {
        return None;
    };
    let Op::Record { record, fields } = &row.operation else {
        return None;
    };
    if *record != id
        || fields.len() != ir.parameters.len()
        || !matches!(wrapped.operation,Op::OptionalRecordSome(v) if v==row.result)
        || !matches!(present.terminator,End::Return(v) if v==wrapped.result)
    {
        return None;
    }
    let mut captured = BTreeMap::new();
    for ((local, _), argument) in present.parameters.iter().zip(&yes.arguments) {
        captured.insert(*local, *inputs.get(argument)?);
    }
    copies(&mut captured, prefix)?;
    if fields
        .iter()
        .enumerate()
        .any(|(i, v)| captured.get(v) != Some(&i))
    {
        return None;
    }
    inputs.get(condition).copied()
}

fn agrees(left: (&Role, &Function), right: (&Role, &Function)) -> bool {
    let ((a, x), (b, y)) = (left, right);
    if x.parameters != y.parameters || x.result != y.result {
        return false;
    }
    match (a, b) {
        (
            Role::Project {
                record,
                field,
                absent,
            },
            Role::Project {
                record: r,
                field: f,
                absent: v,
            },
        ) => (record, field, absent) == (r, f, v),
        (Role::Construct(r), Role::Construct(s)) if r == s => {
            condition(x, *r).is_some_and(|slot| condition(y, *s) == Some(slot))
        }
        _ => false,
    }
}

fn rust_selection(names: &[String]) -> Result<Vec<u8>, String> {
    serde_json::to_vec(&json!({
        "roots":names,
        "exports":names.iter().enumerate().map(|(i,name)|json!({"name":name,"function":i})).collect::<Vec<_>>(),
        "boundary":"checked_rust_scalars"
    })).map_err(|e|e.to_string())
}

pub fn emit_aeneas(input: &[u8], spec: &[u8]) -> Result<(String, String), String> {
    let (module, types, order) = append_aeneas(input, spec, None)?;
    let output = module.finish(&order).map_err(|e| e.to_string())?;
    Ok((output.source().to_owned(), types))
}

pub(in crate::compilation) fn append_aeneas(
    input: &[u8],
    spec: &[u8],
    prior: Option<backend_js::ClosedModule>,
) -> Result<(backend_js::ClosedModule, String, Vec<String>), String> {
    let mut manifest = unit::partition_manifest(spec)?;
    let artifacts = manifest.source_artifacts.take();
    if !matches!(manifest.boundary, unit::BoundarySpec::Scalars) || !unit::ordered_direct(&manifest)
    {
        return Err(BAD.into());
    }
    let names = unit::payloads::result_roots(&manifest.roots)?;
    let bound = aeneas_core::record_options::lower(input, &manifest.roots, artifacts.as_ref())?;
    super::check(&bound.source, &rust_selection(&names)?)?;
    let mut options = unit::Program {
        functions: vec![],
        records: bound.program.records,
        enums: bound.program.enums,
    };
    let mut records = Vec::new();
    let mut exports = Vec::new();
    let mut sums = Vec::new();
    let mut sum_spec = unit::Manifest {
        roots: vec![],
        exports: vec![],
        boundary: unit::BoundarySpec::Scalars,
        source_artifacts: None,
        payload_views: vec![],
    };
    let mut offsets = Vec::new();
    let mut scalar_exports = Vec::new();
    let order = manifest
        .exports
        .iter()
        .map(|e| e.name.clone())
        .collect::<Vec<_>>();
    // Check original declaration identity before numbering each section.
    for (((root, name), function), export) in manifest
        .roots
        .iter()
        .zip(&names)
        .zip(bound.program.functions)
        .zip(manifest.exports)
    {
        let caller = bound
            .source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|d| {
                d.item_meta.is_local
                    && d.item_meta
                        .name
                        .last()
                        .and_then(crate::llbc::PathPart::ident)
                        == Some(name)
            })
            .ok_or(BAD)?;
        let word = c::Type::UInt(c::UInt::U32);
        if function.parameters == [word] && function.result == word {
            aeneas_core::offset::authenticate(&bound.source, caller, &function)
                .map_err(|_| BAD.to_owned())?;
            scalar_exports.push(c::Export {
                name: export.name,
                function: c::FunctionId(offsets.len()),
            });
            offsets.push(function);
            continue;
        }
        if function.parameters == [c::Type::Record(c::RecordId(0)); 2] && function.result == word {
            let inputs = caller.signature["inputs"].as_array().ok_or(BAD)?;
            if inputs.len() != 2 {
                return Err(BAD.into());
            }
            for ty in inputs {
                unit::word_vectors::check_row_name(&bound.source, ty, root, &bound.nominal, BAD)?;
            }
            sum_spec.roots.push(root.clone());
            sum_spec.exports.push(unit::ExportSpec {
                name: export.name,
                function: sums.len(),
            });
            sums.push(function);
            continue;
        }
        let input = &caller.signature["inputs"][0];
        let option = if input["Untagged"]["Adt"].is_object() {
            input
        } else {
            &caller.signature["output"]
        };
        unit::word_vectors::check_row_name(
            &bound.source,
            &option["Untagged"]["Adt"]["generics"]["types"][0],
            root,
            &bound.nominal,
            BAD,
        )?;
        records.push(name.clone());
        exports.push(c::Export {
            name: export.name,
            function: c::FunctionId(options.functions.len()),
        });
        options.functions.push(function);
    }
    if records.is_empty() {
        return Err(BAD.into());
    }
    let rust = unit::compile(
        "llbc",
        artifacts.as_ref().ok_or(BAD)?.llbc.as_bytes(),
        &rust_selection(&records)?,
    )?;
    let width = c::PointerWidth::Bits64;
    let boundary = c::Boundary::CheckedRustScalars;
    let functional = unit::validate_program(options, width, boundary, exports, vec![], None)?;
    let witness = Checked::new(&rust)?;
    let checked = Checked::new(&functional)?;
    if rust.records() != functional.records()
        || functional.records().len() != 1
        || rust.functions().len() != records.len()
        || functional.functions().len() != records.len()
    {
        return Err(BAD.into());
    }
    for (a, b) in functional.exports().iter().zip(rust.exports()) {
        let i = a.function.0;
        let j = b.function.0;
        if !agrees(
            (&checked.roles()[i], functional.functions()[i].ir()),
            (&witness.roles()[j], rust.functions()[j].ir()),
        ) {
            return Err(BAD.into());
        }
    }
    let mut types = String::new();
    // A joined record-option section is limited to its own direct roles.
    if prior.is_some() && (!offsets.is_empty() || !sums.is_empty()) {
        return Err(BAD.into());
    }
    let mut module = prior.unwrap_or_else(|| backend_js::ClosedModule::new(width));
    if !offsets.is_empty() {
        let scalars = c::CompilationUnit::validate(offsets, scalar_exports, boundary, width)
            .map_err(|e| e.to_string())?;
        types.push_str(&crate::declarations::emit(&scalars)?);
        module = module.with_unit(&scalars).map_err(|e| e.to_string())?;
    }
    if !sums.is_empty() {
        // Keep caller-owned inputs live. A field-sum root must never go
        // through the fresh option decoder or the scalar companion path.
        let reads = unit::payloads::LiveUnit::field_sums(
            unit::Program {
                functions: sums,
                records: functional.records().to_vec(),
                enums: vec![],
            },
            bound.source,
            bound.nominal,
            sum_spec,
        )?;
        types.push_str(&reads.section_declarations()?);
        module = reads.append(module)?;
    }
    types.push_str(&crate::declarations::record_options(&checked)?);
    let joined = module
        .with_record_options(&checked)
        .map_err(|e| e.to_string())?;
    Ok((joined, types, order))
}
