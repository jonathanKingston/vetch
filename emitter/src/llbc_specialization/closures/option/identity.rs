//! Require the canonical inherent declaration, generic signature, FnOnce
//! implementation and each no-op destruction witness before dropping a call.
use super::*;
const INVALID: &str = "invalid scalar Option closure evidence";

fn marker(t: &Value, name: &str) -> Result<usize> {
    let path = json!([{"Ident":["core",0]},{"Ident":["marker",0]},{"Ident":[name,0]}]);
    let mut decls = array(&t["trait_decls"])?
        .iter()
        .filter(|d| d["item_meta"]["name"] == path);
    let d = decls.next().ok_or(INVALID)?;
    let m = &d["item_meta"];
    if decls.next().is_some()
        || m["lang_item"] != name
        || m["is_local"] != false
        || m["is_extern"] != false
        || m["has_errors"] != false
    {
        return Err(INVALID.into());
    }
    index(&d["def_id"])
}

pub(super) fn copy(t: &Value, ty: &Value) -> Result<Value> {
    let key = json!({"id":marker(t,"Copy")?,"generics":args(json!([ty]))});
    let mut matches = array(&t["trait_impls"])?
        .iter()
        .filter(|d| d["impl_trait"] == key);
    let imp = matches.next().ok_or("missing scalar Copy implementation")?;
    if matches.next().is_some()
        || imp["is_negative"] != false
        || imp["is_unsafe"] != false
        || generic(imp)
    {
        return Err("invalid scalar Copy implementation".into());
    }
    Ok(
        json!({"Untagged":{"kind":{"TraitImpl":{"id":imp["def_id"],"generics":empty_generics()}},"trait_decl_ref":key}}),
    )
}

fn parameter(index: usize, name: &str, variance: &str) -> Value {
    json!({"index":index,"name":name,"variance":variance})
}
fn variable(index: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Free":index}}})
}
fn parameters() -> Value {
    json!({"regions":[],"types":[parameter(0,"T","Unknown")],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}

struct Schema {
    signature: Value,
    tuple: Value,
    result: Value,
    predicates: Vec<Value>,
}

struct Standard {
    method: Method,
    option: usize,
    tuple: usize,
    once: usize,
    destruct: usize,
}

impl Standard {
    // Instantiate the same schema twice. The opaque method has free type
    // variables, while its call must provide concrete scalar arguments.
    fn schema(&self, t: &Value, u: &Value, f: &Value) -> Schema {
        use Method::*;
        let method = self.method;
        let source = option(self.option, t);
        let mut inputs = vec![source.clone()];
        if method == MapOr {
            inputs.push(u.clone());
        }
        inputs.push(f.clone());
        let boolean = json!({"Untagged":{"Scalar":"Bool"}});
        let output = match method {
            Map | AndThen => option(self.option, u),
            MapOr => u.clone(),
            UnwrapOrElse => t.clone(),
            OrElse | Filter => source,
            SomeAnd | NoneOr => boolean.clone(),
        };
        let result = if method == Map {
            u.clone()
        } else if method == Filter {
            boolean
        } else {
            output.clone()
        };
        let fields = if method.on_none() {
            json!([])
        } else if method == Filter {
            json!([{"Untagged":{"Ref":[{"Var":{"Bound":[0,0]}},t,"Shared"]}}])
        } else {
            json!([t])
        };
        let tuple =
            json!({"Untagged":{"Adt":{"id":self.tuple,"builtin":"Tuple","generics":args(fields)}}});
        let destructor = |ty: &Value| json!({"id":self.destruct,"generics":args(json!([ty]))});
        let mut predicates = vec![
            json!({"id":self.once,"generics":args(json!([f,tuple,result]))}),
            destructor(f),
        ];
        if method == MapOr {
            predicates.push(destructor(u));
        }
        if matches!(method, OrElse | Filter) {
            predicates.push(destructor(t));
        }
        Schema {
            signature: json!({"is_unsafe":false,"is_variadic":false,"abi":"Rust","inputs":inputs,"output":output}),
            tuple,
            result,
            predicates,
        }
    }

    fn binders(&self, i: usize) -> Value {
        if i == 0 && self.method == Method::Filter {
            json!([{"index":0,"name":null,"variance":"Unknown","mutability":"Unknown","late_bound":false}])
        } else {
            json!([])
        }
    }
    fn declaration(&self, t: &Value, d: &Value) -> Result<()> {
        let meta = &d["item_meta"];
        let bound = json!({"Untagged":{"TypeVar":{"Bound":[0,0]}}});
        let binder = json!({"Impl":{"Ty":{"params":parameters(),"skip_binder":option(self.option,&bound),"kind":"InherentImplBlock"}}});
        let path = json!([{"Ident":["core",0]},{"Ident":["option",0]},binder,{"Ident":[meta["name"][3]["Ident"][0],0]}]);
        let mut names = array(&t["fun_decls"])?
            .iter()
            .enumerate()
            .filter(|(_, other)| {
                other["def_id"] == d["def_id"] || other["item_meta"]["name"] == path
            });
        let indexed = names.next().is_some_and(|(slot, other)| {
            d["def_id"] == slot && other["def_id"] == slot && other["item_meta"]["name"] == path
        }) && names.next().is_none();
        let mut params = parameters();
        let mut types = vec![parameter(0, "T", "Unknown")];
        if self.method.mapped() {
            types.push(parameter(
                1,
                "U",
                if self.method == Method::MapOr {
                    "Invariant"
                } else {
                    "Covariant"
                },
            ));
        }
        let template = self.schema(&variable(0), &variable(1), &variable(types.len()));
        let name = if matches!(self.method, Method::SomeAnd | Method::NoneOr) {
            "T1"
        } else if self.method == Method::Filter {
            "P"
        } else {
            "F"
        };
        types.push(parameter(types.len(), name, "Contravariant"));
        params["types"] = Value::Array(types);
        let mut clauses = vec![];
        for (i, predicate) in template.predicates.iter().enumerate() {
            clauses.push(json!({"clause_id":i,"origin":"WhereClauseOnFn","span":d["generics"]["trait_clauses"][i]["span"],"trait_":{
                "regions":self.binders(i),"outlives":[],"skip_binder":predicate
            }}));
        }
        params["trait_clauses"] = Value::Array(clauses);
        if !indexed
            || meta["name"] != path
            || meta["is_local"] != false
            || meta["is_extern"] != false
            || meta["attr_info"]["public"] != true
            || meta["opacity"] != "Foreign"
            || meta["has_errors"] != false
            || !meta["lang_item"].is_null()
            || !meta["diagnostic_item"].is_null()
            || d["src"] != json!({"InherentImpl":{"self_ty":option(self.option,&variable(0))}})
            || d["body"] != "Opaque"
            || d["signature"] != template.signature
            || d["generics"] != params
        {
            return Err("invalid standard Option combinator declaration".into());
        }
        Ok(())
    }
}

pub(super) fn check(
    t: &Value,
    d: &Value,
    method: Method,
    c: &Value,
    state: usize,
    closure: &Closure,
    bound: usize,
) -> Result<()> {
    let call = &c["call"];
    let receiver = &call["args"][0]["Move"]["ty"];
    let signature = Standard {
        method,
        option: index(&receiver["Untagged"]["Adt"]["id"])?,
        tuple: index(&closure.tuple["Untagged"]["Adt"]["id"])?,
        once: closure.trait_id,
        destruct: marker(t, "Destruct")?,
    };
    signature.declaration(t, d)?;
    let generics = &call["func"]["Regular"]["generics"];
    let types = array(&generics["types"])?;
    let f = types.last().ok_or(INVALID)?;
    let adt = &f["Untagged"]["Adt"];
    let allowed = |ty: &Value| match &closure.text_payload {
        Some(string) => ty == string,
        None => scalar(ty),
    };
    if types.len() != 2 + usize::from(method.mapped())
        || !allowed(&types[0])
        || (method.mapped() && !allowed(&types[1]))
        || adt["id"] != state
        || !adt["builtin"].is_null()
        || !regions(&adt["generics"], closure.lifetimes, bound)
        || closure.borrowed
    {
        return Err(INVALID.into());
    }
    let mut concrete = signature.schema(&types[0], &types[1], f);
    let mut implementation = adt["generics"].clone();
    if closure.by_ref != (method == Method::Filter) {
        return Err(INVALID.into());
    }
    if closure.by_ref {
        let lifetime = &generics["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["generics"]
            ["regions"][closure.lifetimes];
        if !region(lifetime, bound) {
            return Err(INVALID.into());
        }
        implementation["regions"]
            .as_array_mut()
            .ok_or(INVALID)?
            .push(lifetime.clone());
        concrete.tuple["Untagged"]["Adt"]["generics"]["types"][0]["Untagged"]["Ref"][0] =
            json!({"Var":{"Free":closure.lifetimes}});
    }
    let mut witnesses = vec![];
    for (i, decl) in concrete.predicates.iter().enumerate() {
        let kind = if i == 0 {
            json!({"TraitImpl":{"id":closure.impl_id,"generics":implementation}})
        } else {
            json!({"BuiltinOrAuto":{"builtin_data":"NoopDestruct","parent_trait_refs":[],"types":[],"vtable":null}})
        };
        witnesses.push(json!({"regions":signature.binders(i),"outlives":[],"skip_binder":{"Untagged":{"kind":kind,"trait_decl_ref":decl}}}));
    }
    let expected = json!({"regions":[],"types":types,"const_generics":[],"trait_refs":witnesses});
    if call["safety"] != "Inherit"
        || generics != &expected
        || receiver != &concrete.signature["inputs"][0]
        || c["dest"]["ty"] != concrete.signature["output"]
        || closure.tuple != concrete.tuple
        || closure.result != concrete.result
    {
        return Err(INVALID.into());
    }
    Ok(())
}
