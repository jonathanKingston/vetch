//! Match the nominal formatting intrinsics and their primitive Display
//! evidence independently of the local schedule. A same-named inherent
//! method or user implementation cannot authorize eliding a call.
use super::*;

pub(super) struct Targets {
    tuple: usize,
    display_trait: usize,
    pub(super) argument: usize,
    pub(super) arguments: usize,
    pub(super) display: usize,
    pub(super) new: usize,
    pub(super) format: usize,
    pub(super) must_use: usize,
    pub(super) drop: usize,
    pub(super) panic: usize,
}

fn unique<T>(mut items: impl Iterator<Item = T>) -> Result<T> {
    let one = items.next().ok_or(TARGET)?;
    if items.next().is_some() {
        return Err(TARGET.into());
    }
    Ok(one)
}

pub(super) fn path(parts: &[l::PathPart], names: &[&str]) -> bool {
    parts.len() == names.len()
        && parts
            .iter()
            .zip(names)
            .all(|(part, name)| matches!(part,l::PathPart::Ident{ident:(s,n)} if s==name && n==0))
}

fn foreign(meta: &l::ItemMeta, lang: Option<&str>) -> bool {
    !meta.is_local
        && !meta.is_extern
        && meta.opacity == "Foreign"
        && meta.lang_item.as_deref() == lang
        && meta.diagnostic_item.is_null()
        && meta.attr_info.public == (lang != Some("PanicInCleanup"))
}

fn formals(region: Value) -> Value {
    let mut params = nominals::binders(false);
    params["regions"] = json!([region]);
    params
}

fn fmt_type(source: &l::Source, name: &[&str], lang: &str) -> Result<usize> {
    let defs = &source.translated.type_decls;
    let t = unique(defs.iter().flatten().filter(|t| {
        t.item_meta.lang_item.as_deref() == Some(lang) || path(&t.item_meta.name, name)
    }))?;
    let expected = formals(json!({"index":0,"name":"'a","variance":"Covariant",
        "mutability":"Shared","late_bound":false}));
    if !foreign(&t.item_meta, Some(lang))
        || !path(&t.item_meta.name, name)
        || t.kind != "Opaque"
        || t.src != "Normal"
        || t.ptr_metadata != "None"
        || serde_json::to_value(&t.generics).ok() != Some(expected)
        || !defs
            .get(t.def_id)
            .and_then(Option::as_ref)
            .is_some_and(|d| std::ptr::eq(d, t))
        || defs
            .iter()
            .flatten()
            .filter(|d| d.def_id == t.def_id)
            .count()
            != 1
    {
        return Err(TARGET.into());
    }
    Ok(t.def_id)
}

fn function<'s>(
    source: &'s l::Source,
    matches: impl Fn(&[l::PathPart]) -> bool,
    lang: Option<&str>,
    src: Value,
    sig: Value,
) -> Result<&'s l::Declaration> {
    let funcs = &source.translated.fun_decls;
    let d = unique(
        funcs
            .iter()
            .flatten()
            .filter(|d| matches(&d.item_meta.name)),
    )?;
    if !foreign(&d.item_meta, lang)
        || d.src != src
        || d.body != "Opaque"
        || d.signature != sig
        || !funcs
            .get(d.def_id)
            .and_then(Option::as_ref)
            .is_some_and(|f| std::ptr::eq(f, d))
        || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
    {
        return Err(TARGET.into());
    }
    Ok(d)
}

fn type_var() -> Value {
    json!({"Untagged":{"TypeVar":{"Free":0}}})
}
fn free(i: usize) -> Value {
    json!({"Var":{"Free":i}})
}
fn reference(trait_id: usize, ty: &Value) -> Value {
    json!({"id":trait_id,"generics":typed_args(std::slice::from_ref(ty))})
}
fn constructor(
    source: &l::Source,
    owner: usize,
    display: bool,
    sig: Value,
) -> Result<&l::Declaration> {
    let (prefix, name, bound) = if display {
        (&["core", "fmt", "rt"][..], "new_display", None)
    } else {
        (&["core", "fmt"][..], "new", Some("'a"))
    };
    let formals = formals(json!({"index":0,"name":bound,"variance":"Unknown",
        "mutability":"Unknown","late_bound":false}));
    let witness = json!({"Impl":{"Ty":{"params":formals,"skip_binder":
        nominal(owner,json!({"Var":{"Bound":[0,0]}})),"kind":"InherentImplBlock"}}});
    function(
        source,
        |parts| {
            matches!(parts,[head @ ..,l::PathPart::Other(imp),last]
        if path(head,prefix) && *imp==witness && path(std::slice::from_ref(last),&[name]))
        },
        None,
        json!({"InherentImpl":{"self_ty":nominal(owner,free(0))}}),
        sig,
    )
}

impl Targets {
    pub(super) fn check(source: &l::Source, text: &Intrinsics, string: &Value) -> Result<Self> {
        let t = &source.translated;
        let tuple = unique(
            t.type_decls
                .iter()
                .flatten()
                .filter(|d| d.src == json!({"Builtin":"Tuple"})),
        )?;
        if tuple.item_meta.is_local
            || tuple.item_meta.is_extern
            || tuple.kind != "Opaque"
            || !t
                .type_decls
                .get(tuple.def_id)
                .and_then(Option::as_ref)
                .is_some_and(|d| std::ptr::eq(d, tuple))
        {
            return Err(TARGET.into());
        }
        let tuple = tuple.def_id;
        let argument = fmt_type(source, &["core", "fmt", "rt", "Argument"], "FormatArgument")?;
        let arguments = fmt_type(source, &["core", "fmt", "Arguments"], "FormatArguments")?;
        let display_trait = unique(t.trait_decls.iter().flatten().filter(|d| {
            d.item_meta.diagnostic_item == "Display"
                || path(&d.item_meta.name, &["core", "fmt", "Display"])
        }))?;
        let m = &display_trait.item_meta;
        if m.is_local
            || m.is_extern
            || !m.attr_info.public
            || m.opacity != "Foreign"
            || m.diagnostic_item != "Display"
            || m.lang_item.is_some()
            || !path(&m.name, &["core", "fmt", "Display"])
            || display_trait.details.get("src") != Some(&json!("Normal"))
            || display_trait.details.get("is_auto") != Some(&json!(false))
            || display_trait.details.get("is_unsafe") != Some(&json!(false))
            || t.trait_decls
                .iter()
                .flatten()
                .filter(|d| d.def_id == display_trait.def_id)
                .count()
                != 1
        {
            return Err(TARGET.into());
        }
        let display_trait = display_trait.def_id;
        let var = type_var();
        let display = constructor(
            source,
            argument,
            true,
            nominals::signature(&[&shared(free(1), &var)], &nominal(argument, free(1))),
        )?;
        let clause = display
            .generics
            .get("trait_clauses")
            .and_then(|g| g.first())
            .ok_or(TARGET)?;
        if display.generics["trait_clauses"].len() != 1
            || clause["clause_id"] != 0
            || clause["trait_"]
                != json!({"regions":[],"outlives":[],"skip_binder":reference(display_trait,&var)})
            || display.generics.get("types").is_none_or(|v| {
                v.as_slice() != [json!({"index":0,"name":"T","variance":"Contravariant"})]
            })
            || display.generics.get("regions").is_none_or(|r| r.len() != 2)
            || !display
                .generics
                .get("const_generics")
                .is_some_and(Vec::is_empty)
        {
            return Err(TARGET.into());
        }
        let length = |i: usize| json!({"Untagged":{"kind":{"Var":{"Free":i}},"ty":usize_ty()}});
        let mut sig = nominals::signature(
            &[
                &shared(free(0), &array(&byte(), length(0))),
                &shared(free(0), &array(&nominal(argument, free(0)), length(1))),
            ],
            &nominal(arguments, free(0)),
        );
        sig["is_unsafe"] = json!(true);
        let new = constructor(source, arguments, false, sig)?;
        let mut params = formals(json!({"index":0,"name":"'a","variance":"Unknown",
            "mutability":"Unknown","late_bound":false}));
        params["const_generics"] =
            json!([{"index":0,"name":"N","ty":usize_ty()},{"index":1,"name":"M","ty":usize_ty()}]);
        if serde_json::to_value(&new.generics).ok() != Some(params) {
            return Err(TARGET.into());
        }
        let normal = |name: &[&str], lang, signature, expected| -> Result<usize> {
            let d = function(source, |p| path(p, name), lang, json!("Normal"), signature)?;
            if serde_json::to_value(&d.generics).ok() != Some(expected) {
                return Err(TARGET.into());
            }
            Ok(d.def_id)
        };
        let format = normal(
            &["alloc", "fmt", "format"],
            None,
            nominals::signature(&[&nominal(arguments, free(0))], string),
            nominals::binders(true),
        )?;
        let mut identity = nominals::binders(false);
        identity["types"] = json!([{"index":0,"name":"T","variance":"Invariant"}]);
        let must_use = normal(
            &["core", "hint", "must_use"],
            None,
            nominals::signature(&[&var], &var),
            identity,
        )?;
        let panic = normal(
            &["core", "panicking", "panic_in_cleanup"],
            Some("PanicInCleanup"),
            nominals::signature(&[], &json!({"Untagged":"Never"})),
            nominals::binders(false),
        )?;
        Ok(Self {
            tuple,
            display_trait,
            argument,
            arguments,
            display: display.def_id,
            new: new.def_id,
            format,
            must_use,
            drop: text.standard_destructor(source)?,
            panic,
        })
    }

    pub(super) fn tuple(&self, fields: &[Value]) -> Value {
        json!({"Untagged":{"Adt":{"id":self.tuple,"generics":typed_args(fields),"builtin":"Tuple"}}})
    }

    fn witness(&self, source: &l::Source, ty: &Value, by_ref: bool) -> Result<Value> {
        let (formal, args) = if by_ref {
            let value = &ty["Untagged"]["Ref"][1];
            let mut args = typed_args(std::slice::from_ref(value));
            args["regions"] = json!([body()]);
            args["trait_refs"] = json!([self.witness(source, value, false)?]);
            (shared(free(0), &type_var()), args)
        } else {
            (ty.clone(), typed_args(&[]))
        };
        let trait_ref = reference(self.display_trait, &formal);
        let impls = source.translated.trait_impls.as_ref().ok_or(TARGET)?;
        let imp = unique(impls.iter().filter(|d| d["impl_trait"] == trait_ref))?;
        let index = id(&imp["def_id"])?;
        let m = &imp["item_meta"];
        let name = m["name"].as_array().ok_or(TARGET)?;
        let (last, head) = name.split_last().ok_or(TARGET)?;
        let prefix = if ty["Untagged"]["Scalar"].get("Integer").is_some() {
            json!([{"Ident":["core",0]},{"Ident":["fmt",0]},{"Ident":["num",0]},{"Ident":["imp",0]}])
        } else {
            json!([{"Ident":["core",0]},{"Ident":["fmt",0]}])
        };
        let [method] = imp["methods"].as_array().ok_or(TARGET)?.as_slice() else {
            return Err(TARGET.into());
        };
        let method = nominals::function(source, id(&method["skip_binder"]["id"])?)?;
        let src = &method.src["TraitImpl"];
        if m["is_local"] != false
            || m["is_extern"] != false
            || m["opacity"] != "Foreign"
            || imp["src"] != "Normal"
            || imp["is_negative"] != false
            || imp["is_unsafe"] != false
            || !impls.get(index).is_some_and(|x| std::ptr::eq(x, imp))
            || impls.iter().filter(|v| v["def_id"] == index).count() != 1
            || prefix.as_array().is_none_or(|v| v.as_slice() != head)
            || last["Impl"]["Trait"]["impl_id"] != index
            || last["Impl"]["Trait"]["is_negative"] != false
            || !foreign(&method.item_meta, None)
            || method.body != "Opaque"
            || method.item_meta.name.last().and_then(l::PathPart::ident) != Some("fmt")
            || src["impl_ref"]["id"] != index
            || src["trait_ref"] != trait_ref
            || src["reuses_default"] != false
        {
            return Err(TARGET.into());
        }
        Ok(
            json!({"regions":[],"outlives":[],"skip_binder":{"Untagged":{
                "kind":{"TraitImpl":{"id":index,"generics":args}},"trait_decl_ref":reference(self.display_trait,ty)
            }}}),
        )
    }

    pub(super) fn display_args(&self, source: &l::Source, ty: &Value) -> Result<Value> {
        let mut params = typed_args(std::slice::from_ref(ty));
        params["regions"] = json!([body(), body()]);
        params["trait_refs"] =
            json!([self.witness(source, ty, ty["Untagged"].get("Ref").is_some())?]);
        Ok(params)
    }
}
