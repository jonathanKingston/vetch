//! Combine two separately certified, disjoint sets of exports from the
//! same source. Both documents retain the exact same extraction header.
//! Classify by the requested indices before opening either envelope.
use super::*;
use crate::aeneas_core::{self, scalar_results as scalar};
use crate::compilation::{BoundarySpec, Manifest};

const BAD: &str = "expected ordered Result groups from one public source";

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Groups {
    tagged_indices: Vec<usize>,
    tagged: String,
    scalar: String,
}

fn checked_scalar(doc: &[u8], mut manifest: Manifest) -> Result<Unit> {
    let artifacts = manifest.source_artifacts.as_ref().ok_or(BAD)?;
    let scalar::Checked {
        program,
        product,
        source,
    } = scalar::bound(doc, &manifest.roots, artifacts)?;
    let roots = manifest.roots.clone();
    manifest.roots = result_roots(&roots)?;
    let ns = roots.first().and_then(|n| n.split_once('.')).ok_or(BAD)?.0;
    let mut ctx = prepare(&source, &manifest, false)?;
    for (i, root) in roots.iter().enumerate() {
        let Some(&Work::Source(id)) = ctx.queue.get(i) else {
            return Err(BAD.into());
        };
        if aeneas_core::qualified_rust_declaration(ns, &source, id).as_ref() != Some(root) {
            return Err(BAD.into());
        }
        let (args, result) = ctx.signature(ctx.function(id)?)?;
        let f = program.functions.get(i).ok_or(BAD)?;
        if args
            .into_iter()
            .ne(f.parameters.iter().copied().map(Ty::Owned))
        {
            return Err(BAD.into());
        }
        match (result, f.result) {
            (Ty::Owned(WORD), WORD) => {}
            (Ty::Owned(Type::Result(rust)), Type::Result(checked)) => {
                for arm in [c::ResultArm::Ok, c::ResultArm::Err] {
                    match (rust.payload(arm), checked.payload(arm)) {
                        (Type::Record(actual), Type::Record(want)) => {
                            let fields = ctx.records.get(actual.0).ok_or(BAD)?;
                            if let Some(expected) = program.records.get(want.0) {
                                let decl = ctx
                                    .nominal
                                    .iter()
                                    .find_map(|(n, v)| (*v == actual).then_some(*n))
                                    .ok_or(BAD)?;
                                let ty = source
                                    .translated
                                    .type_decls
                                    .get(decl)
                                    .and_then(Option::as_ref)
                                    .ok_or(BAD)?;
                                let path = aeneas_core::qualified_rust_path(
                                    ns,
                                    &source.translated.crate_name,
                                    &ty.item_meta.name,
                                )
                                .ok_or(BAD)?;
                                if fields != expected || product.as_ref() != Some(&path) {
                                    return Err(BAD.into());
                                }
                            } else if want.0 != program.records.len()
                                || program.inner_pack.is_none()
                                || ctx.sums.get(&actual) != Some(&Sum::Result)
                                || fields.fields
                                    != c::result_packing::fields(scalar::inner_layout())?
                            {
                                return Err(BAD.into());
                            }
                        }
                        (a, b) if a == b => {}
                        _ => return Err(BAD.into()),
                    }
                }
            }
            _ => return Err(BAD.into()),
        }
    }
    scalar_results::finish(manifest, program, BTreeMap::new())
}

pub fn emit(input: &[u8], spec: &[u8]) -> Result<(String, String)> {
    let manifest = checked_manifest(spec)?;
    let names = result_roots(&manifest.roots)?;
    let source = manifest.source_artifacts.as_ref().ok_or(BAD)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || !(2..=128).contains(&names.len())
        || manifest.exports.len() != names.len()
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || e.name != names[i]
                || !backend_js::is_binding_name(&e.name)
                || e.name.starts_with('$')
        })
    {
        return Err(BAD.into());
    }
    let group: Groups = serde_json::from_slice(input).map_err(|_| BAD)?;
    if group.tagged_indices.is_empty()
        || group.tagged_indices.len() >= names.len()
        || group.tagged_indices.iter().any(|&i| i >= names.len())
        || group
            .tagged_indices
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
    {
        return Err(BAD.into());
    }
    let mut module = backend_js::ClosedModule::new(c::PointerWidth::Bits64);
    let mut types = String::new();
    for (slot, tagged) in [true, false].into_iter().enumerate() {
        let selection = (0..names.len())
            .filter(|i| group.tagged_indices.contains(i) == tagged)
            .collect::<Vec<_>>();
        let spec=serde_json::to_vec(&json!({
            "roots":selection.iter().map(|&i|&manifest.roots[i]).collect::<Vec<_>>(),
            "exports":selection.iter().enumerate().map(|(j,&i)|json!({"name":names[i],"function":j})).collect::<Vec<_>>(),
            "boundary":"checked_rust_scalars",
            "source_artifacts":{"module_name":source.module_name,"llbc":source.llbc,"lean_module":source.lean_module}
        })).map_err(|_|BAD)?;
        let unit = if tagged {
            tagged_results::compile_aeneas(group.tagged.as_bytes(), &spec)?
        } else {
            checked_scalar(group.scalar.as_bytes(), checked_manifest(&spec)?)?
        };
        types.push_str(&unit.named_declarations(&format!("$Payload{slot}_"))?);
        module = LiveUnit {
            unit,
            plan: Plan::default(),
        }
        .append(module)?;
    }
    let js = module.finish(&names).map_err(|e| e.to_string())?;
    Ok((js.source().to_owned(), types))
}
