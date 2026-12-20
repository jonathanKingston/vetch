//! A payload module is an ordered list of independently certified, one-root
//! documents from one extraction. Resolve every private helper locally.
//! Only the Oxc scope is shared. No document supplies a new host or root.
use super::*;
use crate::compilation::BoundarySpec;

const BAD: &str = "expected one payload document per public root from the same extraction";

fn selected(doc: &[u8], spec: &[u8]) -> Result<LiveUnit> {
    // Each reader checks its own envelope, the exact source artifacts,
    // the named public root and its complete admission policy. Never try a
    // different reader on rejection. Producers emit the canonical prefix.
    let unit = if doc.starts_with(br#"{"aeneas_payload_outputs":"#) {
        word_outputs::compile_aeneas(doc, spec)?
    } else if doc.starts_with(br#"{"aeneas_nested_payloads":"#) {
        nested_outputs::compile_aeneas(doc, spec)?
    } else if doc.starts_with(br#"{"aeneas_payload_records":"#) {
        word_outputs::compile_record(doc, spec)?
    } else if doc.starts_with(br#"{"aeneas_payload_reads":"#) {
        return compile_tagged_reads(doc, spec);
    } else if doc.starts_with(br#"{"aeneas_payload_maps":"#) {
        return compile_tagged_maps(doc, spec);
    } else if doc.starts_with(br#"{"aeneas_payload_pairs":"#) {
        return compile_tagged_pairs(doc, spec);
    } else if doc.starts_with(br#"{"aeneas_nested_reads":"#) {
        return compile_nested_reads(doc, spec);
    } else {
        return Err(BAD.into());
    };
    // Fresh constructors have no public borrowed input. bind_views checks
    // that an empty observation plan really is sufficient for this unit.
    Ok(LiveUnit {
        unit,
        plan: Plan::default(),
    })
}

pub fn emit(input: &[u8], spec: &[u8]) -> Result<(String, String)> {
    let manifest = checked_manifest(spec)?;
    let names = result_roots(&manifest.roots)?;
    let source = manifest.source_artifacts.as_ref().ok_or(BAD)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars)
        || !(2..=128).contains(&names.len())
        || names.len() != manifest.exports.len()
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || e.name != names[i]
                || !backend_js::is_binding_name(&e.name)
                || e.name.starts_with('$')
        })
    {
        return Err(BAD.into());
    }
    let docs: Vec<String> = serde_json::from_slice(input).map_err(|_| BAD)?;
    if docs.len() != names.len() {
        return Err(BAD.into());
    }
    let mut module = backend_js::ClosedModule::new(c::PointerWidth::Bits64);
    let mut types = String::new();
    for (i, doc) in docs.iter().enumerate() {
        let selection=serde_json::to_vec(&json!({
            "roots":[manifest.roots[i]],"exports":[{"name":names[i],"function":0}],
            "boundary":"checked_rust_scalars",
            "source_artifacts":{"module_name":source.module_name,"llbc":source.llbc,"lean_module":source.lean_module}
        })).map_err(|_|BAD)?;
        let unit = selected(doc.as_bytes(), &selection)?;
        types.push_str(&unit.unit.named_declarations(&format!("$Payload{i}_"))?);
        module = unit.append(module)?;
    }
    let output = module.finish(&names).map_err(|e| e.to_string())?;
    Ok((output.source().to_owned(), types))
}
