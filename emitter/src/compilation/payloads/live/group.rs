//! A payload module is an ordered list of independently certified, one-root
//! documents from one extraction. Resolve every private helper locally.
//! Only the Oxc scope is shared. No document supplies a new host or root.
use super::*;
use crate::compilation::BoundarySpec;

const BAD: &str = "expected one payload document per public root from the same extraction";

// This is a selection hint, never a source witness. Resolve signatures
// with the existing nominal reader and select exactly one checker for
// each public root. A failed checker must stop the entire group.
pub fn select_payload_group(source: &l::Source, spec: &[u8]) -> Result<Option<Vec<&'static str>>> {
    let t = &source.translated;
    let carries_data = |ty: &Value| {
        ty["Untagged"]["Adt"]["id"]
            .as_u64()
            .and_then(|i| usize::try_from(i).ok())
            .and_then(|i| t.type_decls.get(i)?.as_ref())
            .filter(|decl| decl.item_meta.is_local)
            .and_then(|decl| decl.kind["Enum"].as_array())
            .is_some_and(|arms| {
                arms.iter().any(|arm| {
                    arm["fields"]
                        .as_array()
                        .is_some_and(|fields| !fields.is_empty())
                })
            })
    };
    let mut produces = false;
    let mut consumes = false;
    for d in t.fun_decls.iter().flatten().filter(|d| {
        d.src == "Normal"
            && d.item_meta.is_local
            && !d.item_meta.is_extern
            && d.item_meta.attr_info.public
    }) {
        produces |= carries_data(&d.signature["output"]);
        consumes |= d.signature["inputs"]
            .as_array()
            .is_some_and(|args| args.iter().any(carries_data));
    }
    if !produces || !consumes {
        return Ok(None);
    }
    let manifest = checked_manifest(spec)?;
    if !(2..=128).contains(&manifest.roots.len()) {
        return Err(BAD.into());
    }
    let mut ctx = prepare(source, &manifest, false)?;
    let mut roles = Vec::new();
    for i in 0..manifest.roots.len() {
        let Some(&Work::Source(id)) = ctx.queue.get(i) else {
            return Err(BAD.into());
        };
        let d = ctx.function(id)?;
        let (args, output) = ctx.signature(d)?;
        let scalar_args = args
            .iter()
            .all(|ty| matches!(ty, Ty::Owned(WORD | Type::Bool)));
        let role = match (args.as_slice(), output) {
            (_, Ty::Owned(Type::Record(r))) if scalar_args && tagged(&ctx, r) => {
                if nested(&ctx, r)? {
                    "nested-payload-outputs"
                } else {
                    "payload-outputs"
                }
            }
            ([Ty::Owned(Type::Record(a))], Ty::Owned(Type::Record(b)))
                if *a == b && tagged(&ctx, b) && !nested(&ctx, b)? =>
            {
                "payload-maps"
            }
            ([Ty::Owned(Type::Record(r))], Ty::Owned(WORD)) if tagged(&ctx, *r) => {
                if nested(&ctx, *r)? {
                    "nested-payload-reads"
                } else {
                    "payload-reads"
                }
            }
            ([Ty::Owned(Type::Record(a)), Ty::Owned(Type::Record(b))], Ty::Owned(WORD))
                if a == b && tagged(&ctx, *a) && !nested(&ctx, *a)? =>
            {
                "payload-pairs"
            }
            (_, Ty::Owned(Type::Record(r))) if scalar_args && contains_tag(&ctx, r) => {
                "payload-records"
            }
            (_, Ty::Owned(WORD)) if scalar_args && observes_record(&mut ctx, d)? => {
                "payload-records"
            }
            _ => return Err(BAD.into()),
        };
        roles.push(role);
    }
    Ok(Some(roles))
}

fn tagged(ctx: &Context<'_>, id: c::RecordId) -> bool {
    ctx.sums.get(&id) == Some(&Sum::Tagged)
}

fn nested(ctx: &Context<'_>, id: c::RecordId) -> Result<bool> {
    for slot in &ctx.records[id.0].fields {
        let Type::Option(c::OptionPayload::Record(record)) = slot.ty else {
            return Err(BAD.into());
        };
        if ctx.records[record.0]
            .fields
            .iter()
            .any(|f| matches!(f.ty, Type::Record(_)))
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn contains_tag(ctx: &Context<'_>, record: c::RecordId) -> bool {
    ctx.records[record.0]
        .fields
        .iter()
        .any(|f| matches!(f.ty,Type::Record(id) if tagged(ctx,id)))
}

fn observes_record(ctx: &mut Context<'_>, d: &l::Declaration) -> Result<bool> {
    let locals: l::Locals =
        serde_json::from_value(d.body["Structured"]["locals"].clone()).map_err(|_| BAD)?;
    let first = locals.arg_count.checked_add(1).ok_or(BAD)?;
    for local in locals.locals.get(first..).ok_or(BAD)? {
        if let l::Type::Adt(adt) = local.ty.get()
            && adt.builtin.is_none()
            && let Type::Record(record) = ctx.adt(adt, 0)?
            && contains_tag(ctx, record)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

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
