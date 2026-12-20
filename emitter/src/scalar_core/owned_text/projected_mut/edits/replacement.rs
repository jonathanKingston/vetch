//! String replacement on a checked writable record. Direct assignments
//! and the indexed editor share the original drop and unwind checks.
use super::*;
use crate::scalar_core::dispatch_prefix::nominals;

pub(crate) struct Store {
    pub(crate) record: l::Id,
    pub(crate) field: usize,
}

pub(crate) fn candidate(d: &l::Declaration, sig: &l::Signature) -> bool {
    matches!(sig.inputs.as_slice(),[r,s] if matches!(r.get(),l::Type::Ref(_,_,l::Mutability::Mut))
        && matches!(s.get(),l::Type::Ref(_,t,l::Mutability::Shared) if promoted_str::is_str(t.get())))
        && unit_type(&d.signature["output"])
        && d.body["Structured"]["body"]["statements"]
            .as_array()
            .is_some_and(|s| s.len() == 14 && s[6]["kind"].get("Drop").is_some())
}

// Require distinct block and statement identities across the normal and
// unwind edges, even when cleanup repeats an assignment.
fn sites(block: &Value, blocks: &mut BTreeSet<u64>, sites: &mut BTreeSet<u64>) -> Result<()> {
    if !blocks.insert(block["id"].as_u64().ok_or(CLEANUP)?) {
        return Err(CLEANUP.into());
    }
    for row in rows(block)? {
        if !sites.insert(row["id"].as_u64().ok_or(CLEANUP)?) {
            return Err(CLEANUP.into());
        }
        let kind = &row["kind"];
        if kind.as_object().is_some_and(|o| o.len() != 1) {
            return Err(CLEANUP.into());
        }
        for k in ["Call", "Drop"] {
            if let Some(raw) = kind.get(k) {
                let size = if k == "Call" { 3 } else { 4 };
                if raw.as_object().is_none_or(|o| o.len() != size) {
                    return Err(CLEANUP.into());
                }
                self::sites(&raw["on_unwind"], blocks, sites)?;
            }
        }
    }
    Ok(())
}

pub(crate) fn check(
    source: &l::Source,
    d: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Store> {
    let scope = Scope::new(source, d, 2)?;
    let slots = scope.slots;
    if slots.len() != 5
        || d.body.as_object().is_none_or(|o| o.len() != 1)
        || !d.item_meta.attr_info.public
        || d.item_meta.name.len() != 2
        || d.item_meta.name[0].ident() != Some(source.translated.crate_name.as_str())
        || !nominals::closed_local(d)
        || !slots.iter().enumerate().all(|(i, v)| {
            v["index"] == i
                && v["mutable"] == matches!(i, 0 | 3 | 4)
                && v["borrowck_constraints"] == json!([])
                && v["drop_flag_for"].is_null()
        })
    {
        return Err(SOURCE.into());
    }
    let receiver = local_type(slots, 1)?;
    let model = reference(receiver, "Mut", scope.bound)?;
    let input = local_type(slots, 2)?;
    let text = reference(input, "Shared", scope.bound)?;
    let string = local_type(slots, 3)?;
    let temp = local_type(slots, 4)?;
    let owner = record(source, model)?;
    nominals::unit(source, scope.unit)?;
    closed(
        source,
        d,
        2,
        &[formal(0, model, "Mut"), formal(1, text, "Shared")],
        scope.unit,
    )?;
    if reference(temp, "Shared", scope.bound)? != text
        || !records.owned_text.canonical_str(parse_type(text)?.get())
        || !records.owned_text.is_string(parse_type(string)?.get())
    {
        return Err(SOURCE.into());
    }
    let [
        start,
        owned_live,
        view_live,
        copy,
        construct,
        view_dead,
        release_old,
        write,
        first,
        second,
        third,
        tail @ ..,
    ] = rows(scope.body)?
    else {
        return Err(SOURCE.into());
    };
    // In a tail expression, rustc assigns the unit return before
    // retiring the moved String. A statement retires it before the
    // implicit return. The write and destructor edges stay in order.
    let (unit, retire, owned_dead) = if first["kind"].get("Drop").is_some() {
        (third, first, second)
    } else {
        (first, second, third)
    };
    sites(scope.body, &mut BTreeSet::new(), &mut BTreeSet::new())?;
    marker(start, "StorageLive", 0)?;
    marker(owned_live, "StorageLive", 3)?;
    marker(view_live, "StorageLive", 4)?;
    let view = local_place(4, temp);
    let borrowed = local_place(2, input);
    let witness = &copy["kind"]["Assign"][1]["Use"][0]["Copy"][1];
    if !schedule::shared_str_copy(source, witness, text, scope.bound)
        || copy["kind"] != json!({"Assign":[view,{"Use":[{"Copy":[borrowed,witness]},"Yes"]}]})
    {
        return Err(SOURCE.into());
    }
    let make = typed_call(construct)?;
    let target = host_window::target(&make);
    let _ = nominals::function(source, target)?;
    let unwind = [2, 1];
    let new = local_place(3, string);
    if !records.owned_text.validate_from_str_call(&make, true)?
        || scope.call(construct, target, 1, &[moved(&view)], string, &unwind)? != &new
    {
        return Err(SOURCE.into());
    }
    let call = &construct["kind"]["Call"]["call"];
    let args = &call["func"]["Regular"]["generics"];
    if *call
        != json!({"func":{"Regular":{"kind":{"Fun":target},"generics":args}},
        "args":[moved(&view)],"safety":"Inherit"})
    {
        return Err(SOURCE.into());
    }
    marker(view_dead, "StorageDead", 4)?;
    let (dest, _) = assigned(write)?;
    let index = dest["kind"]["Projection"][1]["Field"][1]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(SOURCE)?;
    if record_field(source, model, index)? != *string
        || *dest != field(&dereference(1, receiver, model), None, index, string)
        || unit["kind"]
            != json!({"Assign":[local_place(0,scope.unit),{"Aggregate":[{"Adt":[scope.unit["Untagged"]["Adt"],null,null]},[]]}]})
    {
        return Err(SOURCE.into());
    }
    marker(owned_dead, "StorageDead", 3)?;
    endings(tail, &unwind, "Return")?;
    replacement_edges(
        source,
        records,
        &scope,
        DropSites {
            release_old,
            write,
            retire,
        },
        dest,
        &new,
        &unwind,
    )?;
    let release = &release_old["kind"]["Drop"];
    let nested = &release["on_unwind"]["statements"][1]["kind"]["Drop"];
    let regions = [
        &receiver["Untagged"]["Ref"][0],
        &input["Untagged"]["Ref"][0],
        &temp["Untagged"]["Ref"][0],
        &args["regions"][0],
        &witness["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0],
        &witness["Untagged"]["trait_decl_ref"]["generics"]["types"][0]["Untagged"]["Ref"][0],
        &release["fn_ptr"]["generics"]["regions"][0],
        &nested["fn_ptr"]["generics"]["regions"][0],
        &retire["kind"]["Drop"]["fn_ptr"]["generics"]["regions"][0],
    ];
    if regions
        .iter()
        .filter_map(|v| v["Body"].as_u64())
        .collect::<BTreeSet<_>>()
        .len()
        != regions.len()
    {
        return Err(SOURCE.into());
    }
    Ok(Store {
        record: owner.def_id,
        field: index,
    })
}

pub(super) struct DropSites<'a> {
    pub(super) release_old: &'a Value,
    pub(super) write: &'a Value,
    pub(super) retire: &'a Value,
}

pub(super) fn replacement_edges<'a>(
    source: &l::Source,
    records: &RecordContext<'_>,
    scope: &Scope<'_>,
    sites: DropSites<'a>,
    field: &Value,
    replacement: &Value,
    ordered: &[l::Id],
) -> Result<&'a Value> {
    let glue = records.owned_text.standard_destructor(source)?;
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(CLEANUP)?;
    let expected_write = json!({"Assign":[field,{"Use":[moved(replacement),"Yes"]}]});
    if sites.write["kind"] != expected_write {
        return Err(SOURCE.into());
    }
    let release = checked_drop(scope, sites.release_old, field, glue)?;
    let retired = checked_drop(scope, sites.retire, replacement, glue)?;
    let [replay, retire_on_unwind, outer @ ..] = rows(&release["on_unwind"])? else {
        return Err(CLEANUP.into());
    };
    if replay["kind"] != expected_write {
        return Err(CLEANUP.into());
    }
    let retired_on_unwind = checked_drop(scope, retire_on_unwind, replacement, glue)?;
    let regions = [release, retired, retired_on_unwind]
        .map(|drop| drop["fn_ptr"]["generics"]["regions"][0]["Body"].as_u64());
    if regions.into_iter().collect::<BTreeSet<_>>().len() != regions.len() {
        return Err(CLEANUP.into());
    }
    endings(outer, ordered, "UnwindResume")?;
    endings(rows(&retired["on_unwind"])?, ordered, "UnwindResume")?;
    let (terminal, args) = rows(&retired_on_unwind["on_unwind"])?
        .split_last()
        .ok_or(CLEANUP)?;
    if terminal["kind"]
        != json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":arguments(json!([]),json!([]))}]})
        || args.len() != ordered.len()
    {
        return Err(CLEANUP.into());
    }
    for (row, arg) in args.iter().zip(ordered) {
        marker(row, "StorageDead", *arg)?;
    }
    Ok(replay)
}

fn checked_drop<'a>(
    scope: &Scope<'_>,
    row: &'a Value,
    owner: &Value,
    glue: l::Id,
) -> Result<&'a Value> {
    let drop = &row["kind"]["Drop"];
    if drop["place"] != *owner {
        return Err(CLEANUP.into());
    }
    wire_drop::check_pointer(
        &drop["fn_ptr"],
        &drop["kind"],
        "Conditional",
        glue,
        json!([]),
        scope.bound,
    )?;
    Ok(drop)
}
