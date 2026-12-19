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

// Partition the unrenamed public roots before running either exporter.
// A scalar observer can belong to either section. Classify it from the
// typed Result temporaries in its own body, never a function name or a
// failed translation. Both sections check their own original signatures
// and exact shared source header again when the group is assembled.
pub fn select_result_group(source: &l::Source, roots: &[String]) -> Result<Option<Vec<usize>>> {
    let t = &source.translated;
    if !(2..=128).contains(&roots.len()) {
        return Ok(None);
    }
    let public: Vec<_> = t
        .fun_decls
        .iter()
        .flatten()
        .filter(|f| {
            f.item_meta.is_local
                && !f.item_meta.is_extern
                && f.item_meta.attr_info.public
                && f.src == "Normal"
        })
        .collect();
    // No new condition for unrelated scalar or enum-only modules.
    let returned = |d: &&l::Declaration| {
        let id = usize::try_from(d.signature["output"]["Untagged"]["Adt"]["id"].as_u64()?).ok()?;
        let decl = t.type_decls.get(id)?.as_ref()?;
        (decl.item_meta.diagnostic_item == "Result").then_some(id)
    };
    if public.iter().filter_map(returned).take(2).count() != 2 {
        return Ok(None);
    }
    let result = l::result_schema::identify(source)?.ok_or(BAD)?;
    if public.len() != roots.len() {
        return Err(BAD.into());
    }
    let mut tagged = vec![];
    let mut direct = [false; 2];
    for (i, (f, root)) in public.into_iter().zip(roots).enumerate() {
        let signature: l::Signature =
            serde_json::from_value(f.signature.clone()).map_err(|_| BAD)?;
        if local_name(source, &f.item_meta)? != *root
            || signature.is_unsafe != false
            || signature.is_variadic
            || signature.abi != "Rust"
            || !f.generics.values().all(Vec::is_empty)
        {
            return Err(BAD.into());
        }
        let locals: l::Locals =
            serde_json::from_value(f.body["Structured"]["locals"].clone()).map_err(|_| BAD)?;
        let raw = &f.body["Structured"]["locals"]["locals"];
        if locals.arg_count != signature.inputs.len()
            || locals.locals.len() <= locals.arg_count
            || locals
                .locals
                .iter()
                .enumerate()
                .any(|(slot, local)| local.index != slot)
            || raw[0]["ty"] != f.signature["output"]
            || (0..locals.arg_count).any(|slot| raw[slot + 1]["ty"] != f.signature["inputs"][slot])
        {
            return Err(BAD.into());
        }
        let mut role = None;
        for local in &locals.locals {
            let l::Type::Adt(adt) = local.ty.get() else {
                continue;
            };
            if adt.id != result.def_id {
                continue;
            }
            let [_, err] = l::result_schema::payloads(result, adt)?.ok_or(BAD)?;
            let is_tagged = match err.get() {
                l::Type::Adt(e) if e.builtin.is_none() => {
                    let decl = t.type_decls.get(e.id).and_then(Option::as_ref).ok_or(BAD)?;
                    if decl.def_id != e.id
                        || !decl.item_meta.is_local
                        || !decl.item_meta.attr_info.public
                    {
                        return Err(BAD.into());
                    }
                    decl.kind.get("Enum").is_some()
                }
                _ => false,
            };
            if local.index == 0 {
                direct[usize::from(is_tagged)] = true;
            }
            if role.replace(is_tagged).is_some_and(|r| r != is_tagged) {
                return Err("mixed Result observer roles".into());
            }
        }
        if role.ok_or(BAD)? {
            tagged.push(i);
        }
    }
    if direct != [true, true] {
        return Err(BAD.into());
    }
    Ok(Some(tagged))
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
