//! Authenticate public roots and every private callee against the original
//! signatures. The functional records place the error before its children.
//! The Rust layout allocates the children before the tagged sum.
use super::*;
use crate::aeneas_core;

const INVALID: &str = "tagged Result disagrees with its original declaration or layout";

pub fn compile_aeneas(input: &[u8], spec: &[u8]) -> Result<Unit> {
    let mut manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars)
        || manifest.roots.len() != manifest.exports.len()
    {
        return Err(INVALID.into());
    }
    let aeneas_core::tagged_results::Checked {
        source,
        mut program,
        names,
        error,
        product,
    } = aeneas_core::tagged_results::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let ns = names
        .first()
        .and_then(|n| n.split_once('.'))
        .ok_or(INVALID)?
        .0;
    let rust_names = result_roots(&names)?;
    manifest.roots = result_roots(&manifest.roots)?;
    let mut ctx = prepare(&source, &manifest, false)?;
    let pair = c::RecordId(program.records.len().checked_sub(1).ok_or(INVALID)?);
    let sum = c::RecordId(pair.0.checked_sub(1).ok_or(INVALID)?);
    let mut observers = BTreeSet::new();
    // Resolve a primitive success first so that the enum and its variants
    // occupy the same prefix regardless of public export order.
    let mut order: Vec<_> = (0..names.len()).collect();
    order.sort_by_key(|&i| {
        matches!(program.functions[i].result,Type::Result(r)
        if r.payload(c::ResultArm::Ok)==Type::Record(pair))
    });
    for i in order {
        let mut matches = source.translated.fun_decls.iter().flatten().filter(|d| {
            d.src == "Normal"
                && aeneas_core::qualified_rust_declaration(ns, &source, d.def_id).as_ref()
                    == Some(&names[i])
        });
        let d = matches.next().ok_or(INVALID)?;
        if matches.next().is_some()
            || !d.generics.values().all(Vec::is_empty)
            || local_name(&source, &d.item_meta)? != rust_names[i]
            || (i < manifest.roots.len() && ctx.queue.get(i) != Some(&Work::Source(d.def_id)))
        {
            return Err(INVALID.into());
        }
        let f = &program.functions[i];
        let (parameters, result) = ctx.signature(d)?;
        if parameters
            .into_iter()
            .ne(f.parameters.iter().copied().map(Ty::Owned))
        {
            return Err(INVALID.into());
        }
        match (result, f.result) {
            (Ty::Owned(WORD), WORD) => {
                observers.insert(i);
            }
            (Ty::Owned(Type::Result(actual)), Type::Result(want))
                if actual.payload(c::ResultArm::Ok) == want.payload(c::ResultArm::Ok)
                    && actual.payload(c::ResultArm::Err) == Type::Record(sum)
                    && want.payload(c::ResultArm::Err) == Type::Record(c::RecordId(0)) => {}
            _ => return Err(INVALID.into()),
        }
    }
    if ctx.nominal.len() != 2
        || ctx.sums.len() != 1
        || !program.enums.is_empty()
        || ctx.records.len() != program.records.len()
    {
        return Err(INVALID.into());
    }
    let key = ctx
        .nominal
        .iter()
        .find_map(|(k, id)| (*id == pair).then_some(*k))
        .ok_or(INVALID)?;
    let data = &source.translated;
    let rust = data
        .type_decls
        .get(key)
        .and_then(Option::as_ref)
        .ok_or(INVALID)?;
    if aeneas_core::qualified_rust_path(ns, &data.crate_name, &rust.item_meta.name) != Some(product)
    {
        return Err(INVALID.into());
    }
    ctx.nominal.remove(&key);
    let (success, slots) = program.records.split_last_mut().ok_or(INVALID)?;
    if ctx.records.pop().as_ref() != Some(success) {
        return Err(INVALID.into());
    }
    word_outputs::labels(ctx, ns, error, sum, slots)?;
    let lowered = aeneas_core::scalar_results::Lowered {
        records: program.records,
        functions: program.functions,
        inner_pack: None,
        observers,
    };
    scalar_results::finish(
        manifest,
        lowered,
        BTreeMap::from([(c::RecordId(0), Sum::Tagged)]),
    )
}
