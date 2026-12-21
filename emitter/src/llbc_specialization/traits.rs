//! Check the part of Charon's dispatch evidence erased by specialization.
//! Only local, safe traits and the primitive Copy marker are admitted.
use super::*;

fn params(p: &Value) -> Result<()> {
    if !keys(
        p,
        &[
            "types",
            "regions",
            "const_generics",
            "trait_clauses",
            "outlives",
            "trait_type_constraints",
        ],
    ) || p["const_generics"] != json!([])
        || p["trait_type_constraints"] != json!([])
    {
        return Err("unsupported specialization parameters or const generics".into());
    }
    for (i, ty) in array(&p["types"])?.iter().enumerate() {
        if ty["index"] != i {
            return Err("generic type parameter identity mismatch".into());
        }
    }
    for (i, clause) in array(&p["trait_clauses"])?.iter().enumerate() {
        if clause["clause_id"] != i
            || clause["trait_"]["regions"] != json!([])
            || clause["trait_"]["outlives"] != json!([])
        {
            return Err("unsupported generic trait binder".into());
        }
    }
    for (i, region) in array(&p["regions"])?.iter().enumerate() {
        if region
            != &json!({"index":i,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true})
        {
            return Err("generic shared region binder mismatch".into());
        }
    }
    Ok(())
}

fn args_shape(args: &Value, p: &Value) -> Result<()> {
    if !keys(args, &["regions", "types", "const_generics", "trait_refs"])
        || args["const_generics"] != json!([])
        || array(&args["types"])?.len() != array(&p["types"])?.len()
        || array(&args["regions"])?.len() != array(&p["regions"])?.len()
        || array(&args["trait_refs"])?.len() != array(&p["trait_clauses"])?.len()
    {
        return Err("specialization argument arity mismatch".into());
    }
    Ok(())
}

fn trait_decl<'a>(t: &'a Value, reference: &Value) -> Result<&'a Value> {
    let decl = &t["trait_decls"][index(&reference["id"])?];
    let marker = &decl["item_meta"];
    if !local(decl)
        && !(marker["is_local"] == false
            && marker["is_extern"] == false
            && marker["lang_item"] == "Copy"
            && marker["diagnostic_item"] == "Copy"
            && marker["name"]
                == json!([{"Ident":["core",0]},{"Ident":["marker",0]},{"Ident":["Copy",0]}])
            && reference["generics"]["types"][0]["Untagged"]
                .get("Scalar")
                .is_some())
    {
        return Err("generic dispatch requires a local trait or primitive Copy".into());
    }
    Ok(decl)
}

fn unbind(binder: &Value) -> Result<&Value> {
    if !keys(binder, &["regions", "outlives", "skip_binder"])
        || binder["regions"] != json!([])
        || binder["outlives"] != json!([])
    {
        return Err("unexpected trait reference binder".into());
    }
    Ok(&binder["skip_binder"])
}

fn arguments(t: &Value, args: &Value, p: &Value, caller: &Value) -> Result<()> {
    args_shape(args, p)?;
    let actual = Arguments::from_value(args)?;
    for (clause, binder) in array(&p["trait_clauses"])?
        .iter()
        .zip(array(&args["trait_refs"])?)
    {
        let witness = unbind(binder)?;
        let expected = substitute(unbind(&clause["trait_"])?, &actual, false)?;
        if witness["Untagged"]["trait_decl_ref"] != expected {
            return Err("generic argument does not discharge its declared trait clause".into());
        }
        reference(t, witness, caller)?;
    }
    Ok(())
}

fn reference(t: &Value, r: &Value, caller: &Value) -> Result<()> {
    let inner = &r["Untagged"];
    let kind = &inner["kind"];
    let declared = &inner["trait_decl_ref"];
    if !keys(r, &["Untagged"])
        || !keys(inner, &["kind", "trait_decl_ref"])
        || kind.as_object().is_none_or(|o| o.len() != 1)
    {
        return Err("malformed static trait reference".into());
    }
    let expected = if let Some(imp) = kind.get("TraitImpl") {
        let d = &t["trait_impls"][index(&imp["id"])?];
        let decl = trait_decl(t, declared)?;
        if !keys(imp, &["id", "generics"])
            || local(d) != local(decl)
            || d["is_negative"] != false
            || d["src"] != "Normal"
            || d["is_unsafe"] != false
        {
            return Err("trait implementation provenance mismatch".into());
        }
        arguments(t, &imp["generics"], &d["generics"], caller)?;
        substitute(
            &d["impl_trait"],
            &Arguments::from_value(&imp["generics"])?,
            false,
        )?
    } else if let Some(clause) = kind.get("Clause") {
        let i = index(&clause[0]["Free"])?;
        if clause != &json!([{"Free":i},{"regions":[]}]) {
            return Err("malformed free trait clause".into());
        }
        unbind(&caller["trait_clauses"][i]["trait_"])?.clone()
    } else if let Some(parent) = kind.get("ParentClause") {
        let i = index(&parent[1])?;
        if array(parent)?.len() != 3
            || parent[2] != json!({"regions":[]})
            || parent[0]["Untagged"]["kind"].get("Clause").is_none()
        {
            return Err("unsupported parent clause reference".into());
        }
        reference(t, &parent[0], caller)?;
        let child = &parent[0]["Untagged"]["trait_decl_ref"];
        let owner = trait_decl(t, child)?;
        let implied = &owner["implied_clauses"][i];
        if implied["clause_id"] != i {
            return Err("invalid parent clause identity".into());
        }
        substitute(
            unbind(&implied["trait_"])?,
            &Arguments::from_value(&child["generics"])?,
            false,
        )?
    } else {
        return Err("unresolved generic trait reference".into());
    };
    if &expected != declared {
        return Err("trait reference and implementation disagree on Self or trait identity".into());
    }
    Ok(())
}

fn method(t: &Value, imp: &Value, role: &Value, entry: &Value, i: usize) -> Result<usize> {
    let owner = &imp["impl_trait"];
    let id = index(&owner["id"])?;
    let key = json!({"TraitMethod":[id,i]});
    let body = &entry["skip_binder"];
    let target = index(&body["id"])?;
    let d = &t["fun_decls"][target];
    let descriptor = &role["skip_binder"];
    params(&role["params"])?;
    let mut instantiated = role["params"].clone();
    // Lifetime constraints on Self are discharged by the local impl.
    instantiated["outlives"] = json!([]);
    if entry["kind"] != key
        || role["kind"] != key
        || entry["params"] != instantiated
        || !local(d)
        || d["item_meta"]["name"]
            .as_array()
            .and_then(|n| n.last())
            .is_none_or(|n| n["Ident"][0] != descriptor["name"])
        || !keys(body, &["id", "generics"])
    {
        return Err("static trait method slot mismatch".into());
    }
    let args = &body["generics"];
    args_shape(args, &d["generics"])?;
    if let Some(src) = d["src"].get("TraitImpl") {
        let link = &src["impl_ref"];
        arguments(t, &link["generics"], &imp["generics"], &d["generics"])?;
        let mut expected = link["generics"].clone();
        expected["regions"] = args["regions"].clone();
        let name = array(&d["item_meta"]["name"])?;
        if src["item_id"] != i
            || src["reuses_default"] != false
            || src["trait_ref"] != *owner
            || link["id"] != imp["def_id"]
            || &expected != args
            || name.split_last().map(|(_, n)| n) != Some(array(&imp["item_meta"]["name"])?)
            || !array(&role["params"]["types"])?.is_empty()
        {
            return Err("static trait method owner mismatch".into());
        }
    } else {
        let src = &d["src"]["TraitDefault"];
        let first = unbind(&args["trait_refs"][0])?;
        let link = &first["Untagged"]["kind"]["TraitImpl"];
        if descriptor["default"]["id"] != target
            || src["item_id"] != i
            || src["trait_ref"]["id"] != id
            || link["id"] != imp["def_id"]
            || first["Untagged"]["trait_decl_ref"] != *owner
            || args["types"][0] != owner["generics"]["types"][0]
            || d["generics"]["trait_clauses"][0]["origin"] != "TraitSelf"
            || d["generics"]["trait_clauses"][0]["trait_"]["skip_binder"] != src["trait_ref"]
        {
            return Err("static default method owner mismatch".into());
        }
        reference(t, first, &imp["generics"])?;
    }
    // Instantiate the trait signature independently of the impl's target.
    // Free variables belong to the impl, bound ones to the method itself.
    let mut bound_args = empty_generics();
    if d["src"].get("TraitDefault").is_some() {
        bound_args["types"] = json!(&array(&args["types"])?[1..]);
    }
    let role_signature = substitute(
        &descriptor["signature"],
        &Arguments::from_value(&owner["generics"])?,
        false,
    )?;
    let expected = substitute(&role_signature, &Arguments::from_value(&bound_args)?, true)?;
    let actual = substitute(&d["signature"], &Arguments::from_value(args)?, false)?;
    if expected != actual {
        return Err("trait slot signature disagrees with the target".into());
    }
    Ok(target)
}

// A targeted extraction can retain the trait's default body even when every
// included impl overrides it. Validate that declaration against the trait's
// own binder. It is never a dispatch target for the overriding impl.
fn overridden_default(t: &Value, trait_: &Value, role: &Value, i: usize) -> Result<usize> {
    let descriptor = &role["skip_binder"];
    let default = &descriptor["default"];
    let target = index(&default["id"])?;
    let d = &t["fun_decls"][target];
    let args = &default["generics"];
    args_shape(args, &d["generics"])?;
    let mut generics = empty_generics();
    generics["types"] = json!([{"Untagged":{"TypeVar":{"Free":0}}}]);
    let owner = json!({"id":trait_["def_id"],"generics":generics});
    let regions: Vec<_> = (0..array(&role["params"]["regions"])?.len())
        .map(|j| json!({"Var":{"Bound":[0,j]}}))
        .collect();
    generics["regions"] = json!(regions);
    generics["trait_refs"] = json!([{"regions":[],"outlives":[],"skip_binder":{
        "Untagged":{"kind":"SelfId","trait_decl_ref":owner}}}]);
    let clause = &d["generics"]["trait_clauses"][0];
    if !local(d)
        || d["item_meta"]["name"] != descriptor["item_meta"]["name"]
        || d["src"] != json!({"TraitDefault":{"trait_ref":owner,"item_id":i}})
        || d["generics"]["types"] != trait_["generics"]["types"]
        || clause["origin"] != "TraitSelf"
        || unbind(&clause["trait_"])? != &owner
        || args != &generics
        || substitute(&d["signature"], &Arguments::from_value(args)?, false)?
            != substitute(
                &descriptor["signature"],
                &Arguments::from_value(&empty_generics())?,
                true,
            )?
    {
        return Err("overridden trait default does not match its slot".into());
    }
    Ok(target)
}

fn implementation(t: &Value, d: &Value, methods: &mut BTreeSet<usize>) -> Result<()> {
    checked_item(d)?;
    params(&d["generics"])?;
    let owner = &d["impl_trait"];
    let trait_ = trait_decl(t, owner)?;
    checked_item(trait_)?;
    let name = array(&d["item_meta"]["name"])?;
    let identity = &name.last().ok_or("missing implementation name")?["Impl"]["Trait"];
    let self_ty = &owner["generics"]["types"][0]["Untagged"];
    let mut args = empty_generics();
    args["types"] = Value::Array(
        (0..array(&d["generics"]["types"])?.len())
            .map(|i| json!({"Untagged":{"TypeVar":{"Free":i}}}))
            .collect(),
    );
    let binding = &identity["impl_trait"]["Untagged"];
    let bound_owner = substitute(
        &binding["skip_binder"],
        &Arguments::from_value(&args)?,
        true,
    )?;
    if identity["impl_id"] != d["def_id"]
        || identity["is_negative"] != false
        || &bound_owner != owner
        || binding["kind"] != "TraitImplBlock"
        || binding["params"]["types"] != d["generics"]["types"]
        || d["consts"] != json!([])
        || d["types"] != json!([])
        || trait_["item_meta"]["name"][0] != json!({"Ident":[t["crate_name"],0]})
        || name[0] != trait_["item_meta"]["name"][0]
        || d["src"] != "Normal"
        || d["is_negative"] != false
        || d["is_unsafe"] != false
        || trait_["src"] != "Normal"
        || trait_["is_unsafe"] != false
        || trait_["is_auto"] != false
        || trait_["consts"] != json!([])
        || trait_["types"] != json!([])
        || !(self_ty.get("Scalar").is_some()
            || self_ty.get("Adt").is_some_and(|adt| {
                adt["id"]
                    .as_u64()
                    .is_some_and(|id| local(&t["type_decls"][id as usize]))
            }))
    {
        return Err("unsupported generic trait implementation".into());
    }
    args_shape(&owner["generics"], &trait_["generics"])?;
    let entries = array(&d["methods"])?;
    let roles = array(&trait_["methods"])?;
    let parents = array(&d["implied_trait_refs"])?;
    let required = array(&trait_["implied_clauses"])?;
    if entries.len() != roles.len() || parents.len() != required.len() {
        return Err("incomplete static implementation".into());
    }
    for (parent, clause) in parents.iter().zip(required) {
        let r = unbind(parent)?;
        let expected = substitute(
            unbind(&clause["trait_"])?,
            &Arguments::from_value(&owner["generics"])?,
            false,
        )?;
        if r["Untagged"]["kind"].get("TraitImpl").is_none()
            || r["Untagged"]["trait_decl_ref"] != expected
        {
            return Err("supertrait implementation mismatch".into());
        }
        reference(t, r, &d["generics"])?;
    }
    for (i, (role, entry)) in roles.iter().zip(entries).enumerate() {
        let selected = method(t, d, role, entry, i)?;
        methods.insert(selected);
        let default = &role["skip_binder"]["default"];
        if !default.is_null() && default["id"] != selected {
            methods.insert(overridden_default(t, trait_, role, i)?);
        }
    }
    Ok(())
}

fn call(t: &Value, d: &Value, func: &Value) -> Result<()> {
    let f = &func["Regular"];
    let args = &f["generics"];
    let kind = &f["kind"];
    if !keys(func, &["Regular"])
        || !keys(f, &["kind", "generics"])
        || kind.as_object().is_none_or(|o| o.len() != 1)
    {
        return Err("generic specialization requires a static direct call".into());
    }
    let caller = &d["generics"];
    let bound = index(&d["body"]["Structured"]["bound_body_regions"])?;
    for region in array(&args["regions"])? {
        if !keys(region, &["Body"]) || index(&region["Body"])? >= bound {
            return Err("out-of-scope generic call region".into());
        }
    }
    if let Some(method) = kind.get("Trait") {
        if array(method)?.len() != 2 {
            return Err("malformed generic method call".into());
        }
        reference(t, &method[0], caller)?;
        let decl = trait_decl(t, &method[0]["Untagged"]["trait_decl_ref"])?;
        let role = &decl["methods"][index(&method[1])?];
        if !local(decl) || !array(&role["params"]["types"])?.is_empty() {
            return Err("only local monomorphic dispatch slots are supported".into());
        }
        return arguments(t, args, &role["params"], caller);
    }
    let target = index(&kind["Fun"])?;
    let callee = &t["fun_decls"][target];
    if !local(callee) {
        return Err("generic specialization refuses foreign calls".into());
    }
    // The bounded work queue deduplicates ordinary recursion. Do not let a
    // recursive edge build a larger type or dictionary before it hits the cap.
    for ty in array(&args["types"])? {
        if mentions(ty, "TypeVar") && ty["Untagged"].get("TypeVar").is_none() {
            return Err("polymorphic type growth is outside generic specialization".into());
        }
    }
    for item in array(&args["trait_refs"])? {
        if mentions(item, "Clause") && unbind(item)?["Untagged"]["kind"].get("Clause").is_none() {
            return Err("generic clause forwarding cannot grow dictionaries".into());
        }
    }
    arguments(t, args, &callee["generics"], caller)?;
    if let Some(src) = callee["src"].get("TraitDefault") {
        let imp = &unbind(&args["trait_refs"][0])?["Untagged"]["kind"]["TraitImpl"];
        let slot = &t["trait_impls"][index(&imp["id"])?]["methods"][index(&src["item_id"])?];
        if slot["skip_binder"]["id"] != target {
            return Err("direct call bypasses the selected override".into());
        }
    }
    Ok(())
}

fn walk(t: &Value, d: &Value, node: &Value) -> Result<()> {
    if let Some(var) = node["Untagged"].get("TypeVar")
        && (!keys(var, &["Free"]) || index(&var["Free"])? >= array(&d["generics"]["types"])?.len())
    {
        return Err("invalid type parameter in generic body".into());
    }
    if let Some(func) = node.get("func") {
        call(t, d, func)?;
    }
    if let Some(adt) = node
        .get("Adt")
        .filter(|v| v.is_object() || v[0].is_object())
    {
        let adt = if adt.is_object() { adt } else { &adt[0] };
        let decl = &t["type_decls"][index(&adt["id"])?];
        if local(decl) {
            if !keys(adt, &["id", "generics", "builtin"]) || !adt["builtin"].is_null() {
                return Err("malformed generic record identity".into());
            }
            args_shape(&adt["generics"], &decl["generics"])?;
        }
    }
    if node["Untagged"].get("trait_decl_ref").is_some() {
        reference(t, node, &d["generics"])?;
    }
    match node {
        Value::Object(map) => {
            for v in map.values() {
                walk(t, d, v)?;
            }
        }
        Value::Array(values) => {
            for v in values {
                walk(t, d, v)?;
            }
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn validate(t: &Value) -> Result<()> {
    let mut methods = BTreeSet::new();
    if mentions(t, "DynTrait") {
        return Err("dyn Trait is outside the specialization subset".into());
    }
    // No foreign impl may be hidden by replacing a generic nominal ID by
    // fresh instance IDs. In particular never erase a source destructor.
    for d in array(&t["trait_impls"])?.iter().filter(|d| !d.is_null()) {
        if local(d) {
            implementation(t, d, &mut methods)?;
        } else {
            for ty in array(&d["impl_trait"]["generics"]["types"])? {
                if let Some(adt) = ty["Untagged"].get("Adt")
                    && local(&t["type_decls"][index(&adt["id"])?])
                {
                    return Err("foreign implementation on generic source record".into());
                }
            }
        }
    }
    for d in array(&t["type_decls"])?.iter().filter(|d| local(d)) {
        checked_item(d)?;
        params(&d["generics"])?;
        if d["src"] != "Normal"
            || array(&d["kind"]["Struct"])?.iter().any(|f| {
                let ty = &f["ty"]["Untagged"];
                ty.get("Scalar").is_none() && ty.get("TypeVar").is_none()
            })
            || !array(&d["generics"]["trait_clauses"])?.is_empty()
            || !array(&d["generics"]["regions"])?.is_empty()
        {
            return Err("generic specialization requires plain local struct declarations".into());
        }
    }
    for d in array(&t["fun_decls"])?.iter().filter(|d| local(d)) {
        checked_item(d)?;
        if d["src"] == "Normal" && generic(d) && d["item_meta"]["attr_info"]["public"] == true {
            return Err("public generic functions cannot be exported".into());
        }
        let p = &d["generics"];
        let regions = array(&p["regions"])?;
        let mut bound = 0;
        for input in array(&d["signature"]["inputs"])? {
            if let Some(r) = input["Untagged"].get("Ref") {
                if r[0] != json!({"Var":{"Free":bound}}) || r[2] != "Shared" || array(r)?.len() != 3
                {
                    return Err("unsupported generic receiver region or mutability".into());
                }
                bound += 1;
            }
        }
        if bound != regions.len() {
            return Err("generic region arity mismatch".into());
        }
        for relation in array(&p["outlives"])? {
            let pair = unbind(relation)?;
            let i = index(&pair[0]["Lub"]["Untagged"]["TypeVar"]["Free"])?;
            let j = index(&pair[1]["Var"]["Free"])?;
            if array(pair)?.len() != 2 || i >= array(&p["types"])?.len() || j >= bound {
                return Err("generic region constraint outside its binder".into());
            }
        }
        params(&d["generics"])?;
        if d["item_meta"]["name"][0] != json!({"Ident":[t["crate_name"],0]})
            || d["signature"]["is_unsafe"] != false
            || d["signature"]["abi"] != "Rust"
            || d["signature"]["is_variadic"] != false
            || !d["body"]["Structured"].is_object()
            || (d["src"] != "Normal" && !methods.contains(&index(&d["def_id"])?))
        {
            return Err(
                "generic functions require ordinary safe Rust bodies or linked local methods"
                    .into(),
            );
        }
        walk(t, d, &d["signature"])?;
        walk(t, d, &d["body"])?;
    }
    Ok(())
}
