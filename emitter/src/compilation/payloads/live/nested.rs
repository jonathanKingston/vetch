//! Match a functional read with its original live observation order.
mod lower;
mod trace;

use super::*;
use crate::aeneas_core;
const BAD: &str = "expected a closed nested payload read matching the Rust source";
pub fn compile_nested_reads(input: &[u8], spec: &[u8]) -> Result<LiveUnit> {
    let mut spec = checked_manifest(spec)?;
    let ([root], [export]) = (spec.roots.as_slice(), spec.exports.as_slice()) else {
        return Err(BAD.into());
    };
    if !matches!(spec.boundary, crate::compilation::BoundarySpec::Scalars) || export.function != 0 {
        return Err(BAD.into());
    }
    backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    let ns = root.split_once('.').ok_or(BAD)?.0.to_owned();
    let aeneas_core::nested_outputs::Output {
        source,
        names,
        sums,
        mut program,
    } = aeneas_core::nested_outputs::read(input, &spec.roots, spec.source_artifacts.as_ref())?;
    spec.roots = result_roots(&spec.roots)?;
    let mut ctx = prepare(&source, &spec, false)?;
    let mut witness = vec![];
    for name in &names {
        let Some(Work::Source(id)) = ctx.queue.get(witness.len()).copied() else {
            return Err(BAD.into());
        };
        if aeneas_core::qualified_rust_declaration(&ns, &source, id).as_ref() != Some(name) {
            return Err(BAD.into());
        }
        let d = ctx.function(id)?;
        let (params, result) = ctx.signature(d)?;
        if result != Ty::Owned(WORD)
            || !matches!(
                params.as_slice(),
                [Ty::Owned(Type::Record(_)) | Ty::Shared(Type::Record(_))]
            )
            || (witness.is_empty() && matches!(params[0], Ty::Shared(_)))
        {
            return Err(BAD.into());
        }
        witness.push(flow::lower(&mut ctx, d, None)?);
    }
    if ctx.queue.len() != names.len()
        || program.functions.len() != names.len()
        || !program.enums.is_empty()
    {
        return Err(BAD.into());
    }
    let mut ids = BTreeMap::new();
    let data = &source.translated;
    for (&id, &record) in &ctx.nominal {
        let d = data
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .ok_or(BAD)?;
        let qualified = aeneas_core::qualified_rust_path(&ns, &data.crate_name, &d.item_meta.name)
            .ok_or(BAD)?;
        ids.insert(record, *sums.get(&qualified).ok_or(BAD)?);
    }
    if ids.values().copied().collect::<BTreeSet<_>>().len() != sums.len() || ids.len() != sums.len()
    {
        return Err(BAD.into());
    }
    for (f, g) in witness.iter().zip(&program.functions) {
        let [Type::Record(input)] = f.parameters.as_slice() else {
            return Err(BAD.into());
        };
        if g.parameters != [Type::Record(*ids.get(input).ok_or(BAD)?)] {
            return Err(BAD.into());
        }
    }
    nested_outputs::restore_labels(&ctx, &ids, &mut program.records)?;
    let exports = vec![c::Export {
        name: export.name.clone(),
        function: c::FunctionId(0),
    }];
    let profile = c::PointerWidth::Bits64;
    let pure = c::CompilationUnit::validate_with_layouts(
        program.functions,
        exports.clone(),
        c::Boundary::CheckedRustScalars,
        profile,
        program.records,
        vec![],
    )
    .map_err(|e| e.to_string())?;
    let mut plan = Plan::default();
    let hosts = plan.extend(&mut ctx, &mut witness, &exports)?;
    let original = c::CompilationUnit::validate_with_hosts(
        witness,
        exports,
        c::Boundary::CheckedRustScalars,
        profile,
        ctx.records,
        vec![],
        hosts,
    )
    .map_err(|e| e.to_string())?;
    // Only functional definitions feed the public module. The LLBC
    // specialization above is a witness for the live observation order.
    let witness = plan;
    let mut plan = Plan {
        offset: pure.functions().len(),
        ..Plan::default()
    };
    let root = plan.register(c::FunctionId(0))?;
    plan.roots.insert(0, root);
    let mut functions = pure
        .functions()
        .iter()
        .map(|f| f.ir().clone())
        .collect::<Vec<_>>();
    for f in pure.functions() {
        functions.push(lower::kernel(&mut plan, pure.records(), f.ir())?);
    }
    let sums = ids.values().map(|id| (*id, Sum::Tagged)).collect();
    let hosts = plan
        .effects
        .iter()
        .enumerate()
        .map(|(i, op)| {
            op.contract(i, pure.records(), &sums)
                .map_err(|e| e.to_string())
        })
        .collect::<Result<Vec<_>>>()?;
    let core = c::CompilationUnit::validate_with_hosts(
        functions,
        pure.exports().to_vec(),
        pure.boundary(),
        profile,
        pure.records().to_vec(),
        vec![],
        hosts,
    )
    .map_err(|e| e.to_string())?;
    trace::check(&original, &witness, &core, &plan, &ids)?;
    let unit = Unit { core, sums };
    unit.check_boundary(false)?;
    Ok(LiveUnit { unit, plan })
}
