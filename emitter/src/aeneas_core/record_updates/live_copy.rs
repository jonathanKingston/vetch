//! The functional source fixes the copy, its result, helper and loop roles.
//! Only the matched original shared borrow can supply the live read order.
use super::*;
use crate::{
    aeneas_drain::layout::{Compare, Owned, Shape},
    external_core::{Effects, snapshot},
    scalar_core::{dispatch_prefix::nominals, vectors::bounded_map::live_snapshot},
};

const ENTRY: &str = "live copy requires the original public traversal and its version helper";
const LINK: &str = "live copy requires the linked String view and owned UTF-8 copy";
const LAYOUT: &str = "live copy layout differs from the selected source records";
const READS: &str = "live copy fields or version disagree with the borrowed traversal";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    live_copy: Plan,
    source_target: source_provenance::SourceTarget,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CopyPlan {
    format: String,
    declaration: String,
    body: String,
    version: String,
    value: u32,
    model: Shape,
    result: Shape,
    items: usize,
    next: usize,
    fields: [usize; 3],
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Plan {
    Snapshot(CopyPlan),
    Filtered(FilteredPlan),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FilteredPlan {
    format: String,
    declaration: String,
    body: String,
    copy: String,
    model: Shape,
    result: Shape,
    items: usize,
    selector: usize,
    fields: [usize; 3],
}

const SELECT: &str = "live selection requires the original public traversal and private copy";
const TAGS: &str = "live selection requires the source selector, fields and exact case actions";

fn check_text(module: &str) -> Result<()> {
    for expected in [
        "\npublic import Aeneas\npublic import AeneasBorrowedText\n",
        concat!(
            "\n@[rust_fun \"alloc::string::{alloc::string::String}::as_str\"]\n",
            "def alloc.string.String.as_str : String → Result Str := AeneasBorrowedText.borrowOwned\n"
        ),
        concat!(
            "\n@[rust_fun\n  \"alloc::string::{core::convert::From<alloc::string::String, &'0 str>}::from\"]\n",
            "def alloc.string.String.Insts.CoreConvertFromShared0Str.from : Str → Result String := AeneasBorrowedText.toOwned\n"
        ),
    ] {
        if module.matches(expected).count() != 1 {
            return Err(LINK.into());
        }
    }
    if module
        .lines()
        .any(|line| line.trim_start().starts_with("axiom "))
    {
        return Err(LINK.into());
    }
    Ok(())
}

fn rows(layout: &Shape, index: usize) -> Result<&Shape> {
    let Shape::Record { fields, .. } = layout else {
        return Err(LAYOUT.into());
    };
    let Some(Shape::Vector { element }) = fields.get(index).map(|f| &f.kind) else {
        return Err(LAYOUT.into());
    };
    Ok(element)
}

fn layout(
    source: &l::Source,
    ns: &str,
    plan: &CopyPlan,
    live: &live_snapshot::LiveSnapshot<'_>,
) -> Result<(Owned, snapshot::Layout)> {
    let w = live.roles();
    if w.pointer_width != c::PointerWidth::Bits64
        || plan.value != w.version_value
        || plan.items != w.input.1
        || plan.next != w.next_id.field
        || plan.fields != w.row_fields.map(|r| r.field)
    {
        return Err(READS.into());
    }
    let (owned, ctx) = records(
        source,
        ns,
        [&plan.model, &plan.result],
        &[
            (w.model, &plan.model),
            (w.task, rows(&plan.model, plan.items)?),
            (w.snapshot, &plan.result),
            (w.saved_task, rows(&plan.result, 2)?),
        ],
        None,
    )?;
    Ok((owned, snapshot::Layout::from_source(live, &ctx.ids)?))
}

fn records<'a>(
    source: &'a l::Source,
    ns: &str,
    roots: [&Shape; 2],
    records: &[(l::Id, &Shape)],
    selector: Option<(l::Id, &str)>,
) -> Result<(Owned, crate::scalar_core::RecordContext<'a>)> {
    let owned = Owned::from_roots(&roots)?;
    let tables = owned.tables();
    let compare = Compare {
        records: &owned.records,
        enums: &owned.enums,
        nominal: Some(&tables),
    };
    let mut ctx = crate::llbc_unit::source_records(source, c::PointerWidth::Bits64, &[], false)?;
    if let Some((nominal, name)) = selector {
        let id = *tables.enum_ids.get(name).ok_or(LAYOUT)?;
        ctx.enums.layouts.clone_from(&owned.enums);
        ctx.enums.bind_existing(nominal, id)?;
    }
    let mut originals = Vec::new();
    for &(id, shape) in records {
        let (fields, name) = traversal::product(source, ns, shape, id, LAYOUT)?;
        let record = *tables.record_ids.get(&name).ok_or(LAYOUT)?;
        if ctx.ids.insert(id, record).is_some() || !shape.matches(c::Type::Record(record), &compare)
        {
            return Err(LAYOUT.into());
        }
        originals.push((record, fields));
    }
    if owned.records.len() != originals.len()
        || owned.enums.len() != usize::from(selector.is_some())
    {
        return Err(LAYOUT.into());
    }
    ctx.layouts.clone_from(&owned.records);
    for (id, fields) in originals {
        for (field, original) in owned.records[id.0].fields.iter().zip(fields) {
            let ty: l::Untagged<l::Type> =
                serde_json::from_value(original["ty"].clone()).map_err(|_| LAYOUT)?;
            if ctx.ty(ty.get())? != field.ty {
                return Err(LAYOUT.into());
            }
        }
    }
    crate::llbc_unit::check_record_traits(
        source,
        &ctx,
        source.translated.fun_decls.iter().flatten(),
    )?;
    Ok((owned, ctx))
}

fn helper(source: &l::Source, ns: &str, id: l::Id, want: &str, error: &str) -> Result<()> {
    let helper = nominals::function(source, id)?;
    let name = local_name(source, &helper.item_meta).ok_or(error)?;
    if !nominals::closed_local(helper)
        || helper.item_meta.attr_info.public
        || want != format!("{ns}.{name}")
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|d| local_name(source, &d.item_meta) == Some(name))
            .count()
            != 1
    {
        return Err(error.into());
    }
    Ok(())
}

fn checked_selection(
    source: &l::Source,
    ns: &str,
    declaration: &l::Declaration,
    plan: &FilteredPlan,
    effects: &mut Effects<'_>,
) -> Result<(Owned, c::Function)> {
    use crate::scalar_core::vectors::bounded_map::{conditional_map::SelectorAction, live_view};
    let live = live_view::certify(source, declaration)?;
    let w = live.roles();
    helper(source, ns, w.clone.declaration, &plan.copy, SELECT)?;
    if w.pointer_width != c::PointerWidth::Bits64
        || plan.items != w.input.1
        || plan.selector != w.tail_selector.field
        || plan.fields != w.clone.fields.map(|r| r.field)
        || plan.fields[1] != w.completion.field
        || w.cases.len() != 3
    {
        return Err(TAGS.into());
    }
    let Shape::Record { fields, .. } = &plan.model else {
        return Err(LAYOUT.into());
    };
    let Some(Shape::Enum {
        nominal,
        discriminants,
    }) = fields.get(plan.selector).map(|f| &f.kind)
    else {
        return Err(TAGS.into());
    };
    let filter = local_nominal(source, w.filter_type, ns, nominal, TAGS)?;
    if !filter.item_meta.attr_info.public || discriminants.len() != 3 {
        return Err(TAGS.into());
    }
    // The checked constructors are in source order. The LLBC branch array
    // need not be in that order, and tags need not equal variant indices.
    for (i, tag) in discriminants.iter().enumerate() {
        let action = w.cases.iter().find(|c| c.tag == *tag).ok_or(TAGS)?.action;
        if !matches!(
            (i, action),
            (0, SelectorAction::Constant(true))
                | (1, SelectorAction::NegateDone { .. })
                | (2, SelectorAction::ReadDone(_))
        ) {
            return Err(TAGS.into());
        }
    }
    let (owned, ctx) = records(
        source,
        ns,
        [&plan.model, &plan.result],
        &[
            (w.model, &plan.model),
            (w.task, rows(&plan.model, plan.items)?),
            (w.output_type, &plan.result),
        ],
        Some((w.filter_type, nominal)),
    )?;
    let function = live.lower_owned(&ctx, effects)?;
    Ok((owned, function))
}

pub(crate) fn lower(
    input: &[u8],
    root: &str,
    artifacts: Option<&SourceArtifacts>,
) -> Result<CheckedUpdates> {
    let doc: Document =
        serde_json::from_slice(input).map_err(|e| format!("Aeneas live copy: {e}"))?;
    let error = match &doc.live_copy {
        Plan::Snapshot(p)
            if p.format == "aeneas-live-copy-v1"
                && p.declaration == root
                && p.body == format!("{root}_loop.body") =>
        {
            ENTRY
        }
        Plan::Filtered(p)
            if p.format == "aeneas-live-selection-v1"
                && p.declaration == root
                && p.body == format!("{root}_loop.body") =>
        {
            SELECT
        }
        Plan::Snapshot(_) => return Err(ENTRY.into()),
        Plan::Filtered(_) => return Err(SELECT.into()),
    };
    let source = source_provenance::bound_source(Some(&doc.source_target), artifacts)?;
    let (ns, declaration) = public_root(&source, root, artifacts, error)?;
    check_text(&artifacts.ok_or(error)?.lean_module)?;
    let id = c::FunctionId(0);
    let mut abi = c::ExternalAbi {
        roots: vec![id],
        capabilities: vec![],
    };
    let mut capabilities = vec![];
    let mut effects = Effects {
        function: id,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let (owned, function) = match &doc.live_copy {
        Plan::Snapshot(plan) => {
            let live = live_snapshot::certify(&source, declaration)?;
            helper(
                &source,
                ns,
                live.roles().version_declaration,
                &plan.version,
                ENTRY,
            )?;
            let (owned, layout) = layout(&source, ns, plan, &live)?;
            (owned, snapshot::owned(layout, plan.value, &mut effects))
        }
        Plan::Filtered(plan) => checked_selection(&source, ns, declaration, plan, &mut effects)?,
    };
    Ok((
        Program {
            functions: vec![function],
            records: owned.records,
            enums: owned.enums,
        },
        capabilities,
        abi,
    ))
}
