//! Literal arguments are either direct shared loans of UTF-8 or a read of
//! Charon's promoted &&str. In the latter case check the complete two-loan
//! initializer and account for its temporary on every cleanup edge.
use super::*;
use crate::scalar_core::RecordContext;

const PROMOTED: &str = "invalid promoted text comparison operand";

fn global(source: &l::Source, n: usize) -> Result<&l::GlobalDeclaration> {
    let globals = &source.translated.global_decls;
    let value = globals.get(n).and_then(Option::as_ref).ok_or(PROMOTED)?;
    if value.def_id != n || globals.iter().flatten().filter(|g| g.def_id == n).count() != 1 {
        return Err(PROMOTED.into());
    }
    Ok(value)
}

pub(super) fn direct(
    source: &l::Source,
    view: &Value,
    step: &Value,
    dest: &Value,
) -> Result<String> {
    let n = id(&step["Assign"][1]["Ref"]["place"]["kind"]["Global"]["id"])?;
    let mut records = RecordContext {
        shared_profile: Some(source.translated.pointer_width()?),
        ..RecordContext::default()
    };
    records.promoted_globals.insert(n, global(source, n)?);
    crate::compilation::string_arguments::returns::literal(&records, step, dest, view)
}

fn path(parent: &[Value], meta: &Value, public: bool) -> Result<Vec<Value>> {
    let names = meta["name"].as_array().ok_or(PROMOTED)?;
    let Some((last, prefix)) = names.split_last() else {
        return Err(PROMOTED.into());
    };
    let index = id(&last["Builtin"][1])?;
    if prefix != parent
        || *last != json!({"Builtin":["PromotedConst",index]})
        || meta["attr_info"]["public"] != public
        || meta["is_local"] != true
        || meta["is_extern"] != false
        || meta["has_errors"] != false
        || meta["opacity"] != "Transparent"
        || !meta["lang_item"].is_null()
        || !meta["diagnostic_item"].is_null()
    {
        return Err(PROMOTED.into());
    }
    Ok(names.clone())
}

fn indexed(source: &l::Source, key: Value, name: &[Value]) -> bool {
    let mut rows = source
        .translated
        .item_names
        .as_array()
        .into_iter()
        .flatten()
        .filter(|e| e["key"] == key);
    rows.next()
        .is_some_and(|e| e["value"].as_array().map(Vec::as_slice) == Some(name))
        && rows.next().is_none()
}

fn initializer(
    source: &l::Source,
    owner: &l::Declaration,
    view: &Value,
    index: usize,
) -> Result<String> {
    let g = global(source, index)?;
    let mut scope = json!(owner.generics);
    let regions = scope["regions"].as_array_mut().ok_or(PROMOTED)?;
    let mut substitutions = args(&[]);
    for (i, r) in regions.iter_mut().enumerate() {
        r["late_bound"] = json!(false);
        substitutions["regions"]
            .as_array_mut()
            .unwrap()
            .push(json!({"Var":{"Free":i}}));
    }
    let mut parent = vec![];
    for part in &owner.item_meta.name {
        let l::PathPart::Ident { ident } = part else {
            return Err(PROMOTED.into());
        };
        parent.push(json!({"Ident":ident}));
    }
    let name = path(&parent, &g.item_meta, false)?;
    let method = id(&g.value["Untagged"]["kind"]["Call"][0]["kind"]["Fun"])?;
    let init = nominals::function(source, method)?;
    let erased = shared(json!("Erased"), &shared(json!("Erased"), view));
    let unit = &g.ptr_metadata["Untagged"]["ty"];
    nominals::unit(source, unit)?;
    if g.src != "Normal"
        || g.global_kind != "AnonConst"
        || g.generics != scope
        || g.ty != erased
        || g.ptr_metadata != json!({"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}})
        || g.value
            != json!({"Untagged":{"kind":{"Call":[{"kind":{"Fun":method},"generics":substitutions},[]]},"ty":erased}})
        || !indexed(source, json!({"Global":index}), &name)
        || !indexed(source, json!({"Fun":method}), &name)
        || !nominals::closed_local(init)
        || init.item_meta.attr_info.public
        || !init.item_meta.name.last().is_some_and(
            |n| matches!(n,l::PathPart::Builtin{builtin:(name,_)} if name=="PromotedConst"),
        )
        || init.item_meta.name.len() != name.len()
        || !init
            .item_meta
            .name
            .iter()
            .zip(&parent)
            .all(|(n, v)| matches!(n,l::PathPart::Ident{ident} if json!({"Ident":ident})==*v))
        || init.src != json!({"GlobalInitializer":{"id":index,"generics":substitutions}})
        || json!(init.generics) != scope
        || init.signature != nominals::signature(&[], &erased)
    {
        return Err(PROMOTED.into());
    }
    let b = &init.body["Structured"];
    let f = Frame {
        locals: b["locals"]["locals"].as_array().ok_or(PROMOTED)?,
        arity: id(&b["locals"]["arg_count"])?,
        steps: b["body"]["statements"].as_array().ok_or(PROMOTED)?,
    };
    if init.body.as_object().is_none_or(|o| o.len() != 1)
        || b["bound_body_regions"] != 4
        || f.arity != 0
        || f.locals.len() != 2
        || f.steps.len() != 5
        || !f.locals.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["mutable"] == true
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
    {
        return Err(PROMOTED.into());
    }
    let loan = json!({"Ref":{
        "kind":"Shared", "place":f.place(1), "ptr_metadata":{"Const":g.ptr_metadata}
    }});
    if *f.ty(0) != shared(json!({"Body":0}), &shared(json!({"Body":1}), view))
        || *f.ty(1) != shared(json!({"Body":2}), view)
        || !f.live(0, 0)
        || !f.live(1, 1)
        || !f.assign(3, 0, loan)
        || f.step(4) != "Return"
    {
        return Err(PROMOTED.into());
    }
    let literal = id(&f.step(2)["Assign"][1]["Ref"]["place"]["kind"]["Global"]["id"])?;
    let inner = global(source, literal)?;
    // Charon publishes the bytes themselves, but keeps the addressable
    // double-reference initializer private to the owner.
    let nested = path(&name, &inner.item_meta, true)?;
    if !indexed(source, json!({"Global":literal}), &nested) {
        return Err(PROMOTED.into());
    }
    direct(source, view, f.step(2), &f.place(1))
}

pub(super) fn plan(
    state: &mut State<'_>,
    owner: &l::Declaration,
) -> Result<BTreeMap<usize, String>> {
    let mut values = BTreeMap::new();
    let f = state.frame;
    // A literal passed directly to a Pattern method has a dedicated
    // temporary released after the inputs, even on earlier unwind edges.
    // Reborrowed literals such as String + "..." have ordinary lifetimes.
    if let [prefix @ .., arg, literal, ret] = f.steps
        && ret["kind"] == "Return"
        && arg["kind"] == json!({"StorageDead":1})
        && let Some(raw) = literal["kind"].get("StorageDead")
    {
        let n = id(raw)?;
        if n <= f.arity || n >= f.locals.len() {
            return Err(PROMOTED.into());
        }
        let slot = f.place(n);
        let direct = prefix.iter().any(|s| {
            let a = &s["kind"]["Assign"];
            a[0] == slot && a[1]["Ref"]["place"]["kind"].get("Global").is_some()
        });
        let pattern = prefix.iter().any(|s| {
            let c = &s["kind"]["Call"]["call"];
            c["args"][1] == json!({"Move":slot})
                && id(&c["func"]["Regular"]["kind"]["Fun"])
                    .ok()
                    .and_then(|i| state.source.translated.fun_decls.get(i))
                    .and_then(Option::as_ref)
                    .and_then(crate::scalar_core::owned_text::prefix::search::classify)
                    .is_some()
        });
        if !direct || !pattern {
            return Err(PROMOTED.into());
        }
        state.cleanup_slots.insert(0, n);
    }
    for (i, s) in f.steps.iter().enumerate() {
        let assign = &s["kind"]["Assign"];
        let read = &assign[1]["Use"][0]["Read"];
        let Some(reference) = read["kind"].get("Global") else {
            continue;
        };
        let index = id(&reference["id"])?;
        let n = id(&assign[0]["kind"]["Local"])?;
        let ty = &read["ty"];
        let r = &ty["Untagged"]["Ref"];
        state.region(&r[0])?;
        let lifetimes = reference["generics"]["regions"]
            .as_array()
            .ok_or(PROMOTED)?;
        for region in lifetimes {
            state.region(region)?;
        }
        let mut arguments = args(&[]);
        arguments["regions"] = json!(lifetimes);
        let global = json!({"Global":{"id":index,"generics":arguments}});
        let rhs = json!({"Use":[{"Read":{"kind":global,"ty":ty}},"Yes"]});
        if n <= f.arity
            || n >= f.locals.len()
            || state.cleanup_slots.contains(&n)
            || i <= values.len() + 1
            || !f.live(values.len() + 1, n)
            || lifetimes.len() != f.arity
            || !state.view(&r[1])
            || *ty != shared(r[0].clone(), &r[1])
            || !f.assign(i, n, rhs)
        {
            return Err(PROMOTED.into());
        }
        let value = initializer(state.source, owner, &state.view, index)?;
        state.cleanup_slots.push(n);
        values.insert(i, value);
    }
    Ok(values)
}
