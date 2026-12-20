//! Terminal copies from owned records. Aeneas describes the selected field,
//! but its value has neither the drop glue nor the live JS receiver identity.
//! Match both inputs before introducing a read-only Core effect.
use super::*;
use crate::scalar_core::{RecordContext, dispatch_prefix::nominals};
use std::collections::BTreeSet;
const BAD: &str = "expected a terminal owned record projection or release";
const LAYOUT: &str = "owned projection layout disagrees with its Rust source";

fn index(value: &Value) -> Result<usize> {
    value
        .as_u64()
        .and_then(|v| usize::try_from(v).ok())
        .ok_or_else(|| BAD.into())
}

// Decode outside-in, then check every nominal receiver from the parameter
// outwards. Only a checked Rust copy can authorize the terminal field.
fn projection(d: &Declaration, records: &[Record]) -> Result<(c::RecordId, Option<Vec<usize>>)> {
    let [Scalar::Record { record }] = d.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let root = c::RecordId(*record);
    if d.result.core() == c::Type::Unit && d.body == json!(["ret", ["unit"]]) {
        return Ok((root, None));
    }
    let ("ret", [expr]) = parts(&d.body)? else {
        return Err(BAD.into());
    };
    let mut value = expr;
    let mut fields = Vec::new();
    while let ("field", [owner, slot, base]) = parts(value)? {
        fields.push((index(owner)?, index(slot)?));
        value = base;
    }
    if *value != json!(["param", 0]) || fields.is_empty() || d.result.core() != WORD {
        return Err(BAD.into());
    }
    let mut ty = c::Type::Record(root);
    let mut path = Vec::new();
    for (owner, slot) in fields.into_iter().rev() {
        if ty != c::Type::Record(c::RecordId(owner)) {
            return Err(BAD.into());
        }
        ty = records
            .get(owner)
            .and_then(|r| r.fields.get(slot))
            .ok_or(BAD)?
            .ty
            .core();
        path.push(slot);
    }
    if ty != WORD {
        return Err(BAD.into());
    }
    Ok((root, Some(path)))
}

fn nominal<'a>(source: &'a l::Source, ns: &str, name: &str) -> Result<&'a l::TypeDeclaration> {
    let mut found =
        source.translated.type_decls.iter().flatten().filter(|d| {
            local_name(source, &d.item_meta).is_some_and(|n| name == format!("{ns}.{n}"))
        });
    let d = found.next().ok_or(LAYOUT)?;
    if found.next().is_some()
        || !d.item_meta.attr_info.public
        || d.item_meta.opacity != "Transparent"
        || !std::ptr::eq(
            source
                .translated
                .type_decls
                .get(d.def_id)
                .and_then(Option::as_ref)
                .ok_or(LAYOUT)?,
            d,
        )
    {
        return Err(LAYOUT.into());
    }
    Ok(d)
}

fn link<'a>(
    doc: &Document,
    pure: &Program,
    ns: &str,
    source: &'a l::Source,
    inputs: &[c::RecordId],
) -> Result<RecordContext<'a>> {
    let mut ctx = crate::llbc_unit::source_records(source, c::PointerWidth::Bits64, &[], false)?;
    ctx.enums.layouts.clone_from(&pure.enums);
    for (id, e) in doc.enums.iter().enumerate() {
        let d = nominal(source, ns, &e.name)?;
        ctx.enums.bind_existing(d.def_id, c::EnumId(id))?;
    }
    let mut rows = Vec::new();
    for (id, r) in doc.records.iter().enumerate() {
        let d = nominal(source, ns, &r.name)?;
        let fields = nominals::plain_fields(source, d.def_id)?;
        if fields.is_empty()
            || fields.len() != r.fields.len()
            || ctx.ids.insert(d.def_id, c::RecordId(id)).is_some()
        {
            return Err(LAYOUT.into());
        }
        rows.push(fields);
    }
    let mut pending = inputs.to_vec();
    let mut records = BTreeSet::new();
    let mut enums = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !records.insert(id) {
            continue;
        }
        let fields = rows.get(id.0).ok_or(LAYOUT)?;
        for (actual, f) in fields.iter().zip(&doc.records[id.0].fields) {
            let ty: l::Untagged<l::Type> =
                serde_json::from_value(actual["ty"].clone()).map_err(|_| LAYOUT)?;
            if actual["name"] != f.name
                || actual["is_positional"] != false
                || ctx.ty(ty.get())? != f.ty.core()
            {
                return Err(LAYOUT.into());
            }
            match f.ty {
                Scalar::Named(Primitive::String | Primitive::U32 | Primitive::OptionalU32) => (),
                Scalar::Record { record }
                | Scalar::Vector {
                    vector: Element::Record { record },
                } => pending.push(c::RecordId(record)),
                Scalar::Enumeration { r#enum } => {
                    enums.insert(r#enum);
                }
                _ => return Err(LAYOUT.into()),
            }
        }
    }
    if records.len() != rows.len() || enums.len() != doc.enums.len() {
        return Err(LAYOUT.into());
    }
    ctx.layouts.clone_from(&pure.records);
    crate::llbc_unit::check_record_traits(
        source,
        &ctx,
        source.translated.fun_decls.iter().flatten(),
    )?;
    Ok(ctx)
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    // The existing decoder evidence is private. Only this explicit role
    // accepts its envelope, and never without the original Rust witness.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Evidence {
        private_aeneas_result: Document,
    }
    let evidence: Evidence =
        serde_json::from_slice(input).map_err(|e| format!("owned projection evidence: {e}"))?;
    let doc = evidence.private_aeneas_result;
    if doc.version != 1 {
        return Err(BAD.into());
    }
    if roots.is_empty()
        || roots.len() > 256
        || doc.records.len() > 256
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(BAD.into());
    }
    let source = source_provenance::bound_source(doc.source_target.as_ref(), artifacts)?;
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
    {
        return Err("owned projections require an unhosted source".into());
    }
    let (ns, _) = roots[0]
        .split_once('.')
        .filter(|(n, _)| !n.is_empty())
        .ok_or(BAD)?;
    let plans = doc
        .functions
        .iter()
        .map(|d| projection(d, &doc.records))
        .collect::<Result<Vec<_>>>()?;
    if !plans.iter().any(|(_, p)| p.is_some()) {
        return Err(BAD.into());
    }
    let (pure, _) = lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::BoundScalar,
        None,
    )?;
    let ctx = link(
        &doc,
        &pure,
        ns,
        &source,
        &plans.iter().map(|p| p.0).collect::<Vec<_>>(),
    )?;
    c::CompilationUnit::validate_with_layouts(
        pure.functions,
        roots
            .iter()
            .enumerate()
            .map(|(i, name)| c::Export {
                name: name.clone(),
                function: c::FunctionId(i),
            })
            .collect(),
        c::Boundary::CheckedRustStrings,
        c::PointerWidth::Bits64,
        pure.records.clone(),
        pure.enums.clone(),
    )
    .map_err(|e| format!("functional owned projection: {e}"))?;
    let mut functions = vec![];
    let mut capabilities = vec![];
    let mut abi = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    for ((root, path), name) in plans.into_iter().zip(roots) {
        let mut matches = source.translated.fun_decls.iter().flatten().filter(|d| {
            local_name(&source, &d.item_meta).is_some_and(|n| *name == format!("{ns}.{n}"))
        });
        let d = matches.next().ok_or(BAD)?;
        if matches.next().is_some() {
            return Err(BAD.into());
        }
        let function = c::FunctionId(functions.len());
        abi.roots.push(function);
        let mut effects = crate::external_core::Effects {
            function,
            capabilities: &mut capabilities,
            abi: &mut abi,
        };
        functions.push(crate::llbc_unit::witness_owned_projection(
            &source,
            d,
            &ctx,
            root,
            path,
            &mut effects,
        )?);
    }
    Ok((
        Program {
            functions,
            records: pure.records,
            enums: pure.enums,
        },
        capabilities,
        abi,
    ))
}
