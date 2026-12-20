//! Live observations for read-only decision trees in the fixed-width
//! functional interchange. The source checker proves the owned interpretation.
//! This opt-in ABI additionally defines when JS observes a caller's properties.
use super::*;

mod arithmetic;
mod nested;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Family {
    Decision,
    Arithmetic,
}

const REFUSE: &str = "expected a read-only functional record decision tree";

// A read and an edit can share a public layout while using different
// checked Core boundaries. Link the validated sections in one Oxc AST.
// No source text, guessed receiver mode or failed admission is reused.
pub fn emit_mixed_products(input: &[u8], selection: &[u8]) -> Result<(String, String)> {
    use crate::compilation::{BoundarySpec, ExportSpec, Manifest};
    let manifest = crate::compilation::partition_manifest(selection)?;
    let bad = "expected one ordered scalar export per mixed product root";
    let mut names = BTreeSet::new();
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || !backend_js::is_binding_name(&e.name)
                || e.name.starts_with('$')
                || !names.insert(&e.name)
        })
    {
        return Err(bad.into());
    }
    let parts = crate::aeneas_core::products::mixed(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let section = |ids: &[usize]| Manifest {
        roots: ids.iter().map(|&i| manifest.roots[i].clone()).collect(),
        exports: ids
            .iter()
            .enumerate()
            .map(|(function, &i)| ExportSpec {
                name: manifest.exports[i].name.clone(),
                function,
            })
            .collect(),
        boundary: BoundarySpec::Scalars,
        // The input has already been authenticated before partitioning.
        source_artifacts: None,
        payload_views: vec![],
    };
    let reads = arithmetic::bound(
        parts.reads,
        parts.source,
        parts.names,
        section(&parts.read_indices),
    )?;
    let (edits, targets) =
        crate::compilation::close_updates(parts.edits, section(&parts.edit_indices), false)?;
    let external = targets.external.as_ref().ok_or(bad)?;
    let effects = external
        .capabilities
        .iter()
        .map(|e| e.id)
        .collect::<Vec<_>>();
    let mut types = reads.section_declarations()?;
    types.push_str(&crate::declarations::external_section(&edits)?);
    let module = reads.append(backend_js::ClosedModule::new(c::PointerWidth::Bits64))?;
    let module = module
        .with_external(
            &edits,
            backend_js::CheckedExternalTargets {
                roots: &external.roots,
                effects: &effects,
            },
        )
        .map_err(|e| e.to_string())?;
    let order = manifest
        .exports
        .into_iter()
        .map(|e| e.name)
        .collect::<Vec<_>>();
    let js = module.finish(&order).map_err(|e| e.to_string())?;
    Ok((js.source().to_owned(), types))
}

pub fn compile_live_aeneas(input: &[u8], manifest: &[u8]) -> Result<LiveUnit> {
    let manifest = checked_manifest(manifest)?;
    if manifest.source_artifacts.is_some() {
        return arithmetic::compile(input, manifest);
    }
    if !matches!(manifest.boundary, crate::compilation::BoundarySpec::Scalars) {
        return Err(REFUSE.into());
    }
    let program = crate::aeneas_core::products::lower(input, &manifest.roots)?;
    finish(program, manifest, Family::Decision)
}

fn finish(
    program: crate::compilation::Program,
    manifest: crate::compilation::Manifest,
    family: Family,
) -> Result<LiveUnit> {
    // Only fixed-width scalar leaves and direct fields reach specialization.
    let original = crate::compilation::close_program(
        program,
        c::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )?;
    let records = original.records();
    if original.boundary() != c::Boundary::CheckedRustScalars
        || !original.host_capabilities().is_empty()
        || original.external_abi().is_some()
        || !original.enums().is_empty()
        || records.iter().any(|layout| {
            layout.fields.is_empty()
                || layout.fields.iter().any(|field| {
                    !matches!(field.ty, Type::Bool | WORD | Type::I32)
                        && !(family == Family::Arithmetic && matches!(field.ty, Type::Record(_)))
                })
        })
    {
        return Err(REFUSE.into());
    }
    let mut functions: Vec<_> = original
        .functions()
        .iter()
        .map(|f| f.ir().clone())
        .collect();
    let mut plan = Plan {
        products: true,
        offset: functions.len(),
        ..Plan::default()
    };
    for export in original.exports() {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
        let public = export.function;
        if family == Family::Arithmetic && functions[public.0].parameters == [WORD] {
            // The checker already validated this independent scalar export.
            continue;
        }
        // A checked direct move passes the validated JS receiver through.
        // Constructing an equal product or reading through a loan has no such authority.
        if family == Family::Arithmetic && arithmetic::transfer(&functions[public.0]) {
            plan.transfers.insert(public.0);
            continue;
        }
        let kernel = plan.register(public)?;
        if plan.roots.insert(public.0, kernel).is_none() {
            let mut body = functions[public.0].clone();
            match family {
                Family::Decision => specialize(&mut body, &mut plan, records)?,
                Family::Arithmetic => {
                    if !nested::specialize(&mut body, records, &mut plan)? {
                        arithmetic::specialize(&mut body, &mut plan)?;
                    }
                }
            }
            functions.push(body);
        }
    }
    // Arithmetic checked one export per root before splitting off the
    // scalar-only roots. Decisions require one live kernel per root.
    if (plan.roots.is_empty() && plan.transfers.is_empty())
        || (family == Family::Decision && plan.roots.len() != plan.offset)
    {
        return Err(REFUSE.into());
    }
    let sums = BTreeMap::new();
    let capabilities = plan
        .effects
        .iter()
        .enumerate()
        .map(|(i, op)| op.contract(i, records, &sums).map_err(|e| e.to_string()))
        .collect::<Result<Vec<_>>>()?;
    let core = c::CompilationUnit::validate_with_hosts(
        functions,
        original.exports().to_vec(),
        original.boundary(),
        original.profile(),
        records.to_vec(),
        vec![],
        capabilities,
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit { core, sums };
    unit.check_boundary(true)?;
    Ok(LiveUnit { unit, plan })
}

// Each arm receives exactly its parent's receiver. Preserve the original
// blocks, result IDs, edges and field indices. No computed receiver, join,
// mutation, host import, or returned identity is permitted.
fn specialize(body: &mut c::Function, plan: &mut Plan, records: &[c::RecordLayout]) -> Result<()> {
    let [Type::Record(parent)] = *body.parameters.as_slice() else {
        return Err(REFUSE.into());
    };
    let signed = records[parent.0]
        .fields
        .iter()
        .any(|field| field.ty == Type::I32);
    if signed {
        if body.result != Type::I32 || body.blocks.len() != 1 {
            return Err(REFUSE.into());
        }
    } else if !matches!(body.result, Type::Bool | WORD) {
        return Err(REFUSE.into());
    }
    body.parameters[0] = Type::WireRecord(parent);
    let mut reads = 0;
    for (i, block) in body.blocks.iter_mut().enumerate() {
        let [(receiver, ty)] = block.parameters.as_mut_slice() else {
            return Err(REFUSE.into());
        };
        if *ty != Type::Record(parent) {
            return Err(REFUSE.into());
        }
        *ty = Type::WireRecord(parent);
        let [step] = block.instructions.as_mut_slice() else {
            return Err(REFUSE.into());
        };
        match step.operation {
            Op::RecordField { record, field } if record == *receiver => {
                reads += 1;
                step.operation = plan.operation(
                    Observation::Field {
                        parent,
                        variant: None,
                        index: field,
                    },
                    vec![record],
                );
            }
            Op::Literal(
                c::Value::Bool(_)
                | c::Value::UInt {
                    ty: c::UInt::U32, ..
                },
            ) => {}
            _ => return Err(REFUSE.into()),
        }
        match &block.terminator {
            c::Terminator::Return(value) if *value == step.result => {}
            c::Terminator::Branch { condition, yes, no }
                if matches!(step.operation, Op::HostCall { .. })
                    && *condition == step.result
                    && [yes, no]
                        .iter()
                        .all(|e| e.target.0 > i && e.arguments == [*receiver]) => {}
            _ => return Err(REFUSE.into()),
        }
    }
    if reads == 0 {
        return Err(REFUSE.into());
    }
    Ok(())
}
