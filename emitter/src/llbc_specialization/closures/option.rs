//! Expand checked scalar Option combinators to ordinary LLBC control flow.
//! The receiver, eager argument and captures are already evaluated. Only
//! the selected arm calls the closure, retaining the original unwind path.
use super::*;
mod identity;

fn args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}

fn option(id: usize, inner: &Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"builtin":null,"generics":args(json!([inner]))}}})
}

/// This only identifies candidate types. The scalar frontend still checks
/// the complete standard Option declaration, tags, layout and payload.
pub(super) fn payload<'a>(t: &Value, ty: &'a Value) -> Option<&'a Value> {
    let adt = &ty["Untagged"]["Adt"];
    let id = index(&adt["id"]).ok()?;
    let inner = &adt["generics"]["types"][0];
    (scalar(inner)
        && t["type_decls"][id]["item_meta"]["name"]
            == json!([{"Ident":["core",0]},{"Ident":["option",0]},{"Ident":["Option",0]}])
        && ty == &option(id, inner))
        .then_some(inner)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Method {
    Filter,
    Map,
    AndThen,
    MapOr,
    UnwrapOrElse,
    SomeAnd,
    NoneOr,
    OrElse,
}
impl Method {
    fn from(d: &Value) -> Option<Self> {
        match d["item_meta"]["name"][3]["Ident"][0].as_str()? {
            "filter" => Some(Self::Filter),
            "map" => Some(Self::Map),
            "and_then" => Some(Self::AndThen),
            "map_or" => Some(Self::MapOr),
            "unwrap_or_else" => Some(Self::UnwrapOrElse),
            "is_some_and" => Some(Self::SomeAnd),
            "is_none_or" => Some(Self::NoneOr),
            "or_else" => Some(Self::OrElse),
            _ => None,
        }
    }
    fn mapped(self) -> bool {
        matches!(self, Self::Map | Self::AndThen | Self::MapOr)
    }
    fn on_none(self) -> bool {
        matches!(self, Self::UnwrapOrElse | Self::OrElse)
    }
}

fn use_value(dest: &Value, operand: Value) -> Value {
    json!({"kind":{"Assign":[dest,{"Use":[operand,"Yes"]}]}})
}
fn aggregate(dest: &Value, fields: Vec<Value>) -> Value {
    let adt = &dest["ty"]["Untagged"]["Adt"];
    json!({"kind":{"Assign":[dest,{"Aggregate":[{"Adt":[adt,fields.len(),null]},fields]}]}})
}
fn mov(place: &Value) -> Value {
    json!({"Move":place})
}
fn live(place: &Value) -> Value {
    json!({"kind":{"StorageLive":place["kind"]["Local"]}})
}
fn dead(place: &Value) -> Value {
    json!({"kind":{"StorageDead":place["kind"]["Local"]}})
}

fn switch(source: &Value, none: Vec<Value>, some: Vec<Value>) -> Value {
    let adt = &source["ty"]["Untagged"]["Adt"];
    let tag = |i: usize| json!([{"Untagged":{"kind":{"Discriminant":[adt,i]},"ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}},i]);
    json!({"Switch":{
        "data":{"scrutinee":{"Discriminant":source},"branches":[tag(0),tag(1)],"fallback":null},
        "branches":[{"statements":none},{"statements":some}]
    }})
}

impl Frame<'_> {
    fn temporary(&mut self, ty: &Value) -> Value {
        let id = self.locals.len();
        let mut local = self.locals[0].clone();
        local["index"] = json!(id);
        local["ty"] = ty.clone();
        local["name"] = Value::Null;
        self.locals.push(local);
        json!({"kind":{"Local":id},"ty":ty})
    }
    pub(super) fn combinator(&mut self, target: usize, c: &Value) -> Result<Option<Value>> {
        let declaration = &self.t["fun_decls"][target];
        let Some(method) = Method::from(declaration) else {
            return Ok(None);
        };
        if local(declaration)
            || declaration["item_meta"]["name"][1] != json!({"Ident":["option",0]})
        {
            return Ok(None);
        }
        let call = &c["call"];
        let operands = array(&call["args"])?;
        if operands.len() != 2 + usize::from(method == Method::MapOr) {
            return Err("invalid Option argument count".into());
        }
        let Some((arg, rest)) = operands.split_last() else {
            return Err("missing Option closure".into());
        };
        // An eager argument must have been materialized by the caller. Do
        // not postpone a projected read, let alone a computation, to None.
        if method == Method::MapOr && rest[1].get("Const").is_none() {
            self.source(&rest[1])?;
        }
        let slot = &self.slots[self.source(arg)?];
        let Shape::State(state) = slot.shape else {
            return Err("expected a concrete Option closure".into());
        };
        let closure = &self.closures[&state];
        let source = self.scalar(&rest[0]["Move"])?;
        let ty = payload(self.t, &source["ty"]).ok_or("expected a scalar Option receiver")?;
        let out = self.scalar(&c["dest"])?;
        let mut arguments: Vec<_> = slot.parts.iter().map(mov).collect();
        identity::check(self.t, declaration, method, c, state, closure, self.bound)?;
        let value = self.temporary(ty);
        let field = json!({"kind":{"Projection":[source,{"Field":[1,0]}]},"ty":ty});
        let witness = identity::copy(self.t, ty)?;
        let mut some = vec![
            live(&value),
            use_value(&value, json!({"Copy":[field,witness]})),
        ];
        let mut none = vec![];
        let result = if matches!(method, Method::Map | Method::Filter) {
            self.temporary(&closure.result)
        } else {
            out.clone()
        };
        if method == Method::Filter {
            arguments.push(json!({"Copy":[value,witness]}));
        } else if !method.on_none() {
            arguments.push(mov(&value));
        }
        let invoke = json!({"kind":{"Call":{
            "call":{"func":{"Regular":{"kind":{"Fun":closure.method},"generics":empty_generics()}},"args":arguments,"safety":"Inherit"},
            "dest":result,"on_unwind":c["on_unwind"]
        }}});
        if method.on_none() {
            none.push(invoke);
            some.push(if method == Method::OrElse {
                aggregate(&out, vec![mov(&value)])
            } else {
                use_value(&out, mov(&value))
            });
        } else {
            if matches!(method, Method::Map | Method::Filter) {
                some.push(live(&result));
            }
            some.push(invoke);
            if method == Method::Map {
                some.push(aggregate(&out, vec![mov(&result)]));
                some.push(dead(&result));
            }
            if method == Method::Filter {
                let false_value = json!({"Untagged":{"kind":{"Bool":false},"ty":result["ty"]}});
                some.push(json!({"kind":{"Switch":{
                    "data":{"scrutinee":{"Value":mov(&result)},"branches":[[false_value,1]],"fallback":0},
                    "branches":[{"statements":[aggregate(&out,vec![mov(&value)])]},{"statements":[aggregate(&out,vec![])]}]
                }}}));
                some.push(dead(&result));
            }
            let fallback = match method {
                Method::Map | Method::AndThen | Method::Filter => aggregate(&out, vec![]),
                Method::SomeAnd | Method::NoneOr => use_value(
                    &out,
                    json!({"Const":{"Untagged":{"kind":{"Bool":method==Method::NoneOr},"ty":out["ty"]}}}),
                ),
                Method::MapOr => {
                    let mut eager = rest[1].clone();
                    self.ordinary(&mut eager)?;
                    use_value(&out, eager)
                }
                _ => return Err("unsupported Option fallback".into()),
            };
            none.push(fallback);
        }
        some.push(dead(&value));
        Ok(Some(switch(&source, none, some)))
    }
}

/// Reuse the standard Option and FnOnce schemas without entering the scalar
/// conversion pass. The caller checks moves, tuple contents and both bodies.
pub(crate) fn check_text_option(
    t: &Value,
    owner: usize,
    site: &Value,
    string: &Value,
    view: &Value,
    bound: usize,
) -> Result<usize> {
    let caller = &t["fun_decls"][owner];
    let call = &site["call"];
    let target = index(&call["func"]["Regular"]["kind"]["Fun"])?;
    let d = &t["fun_decls"][target];
    let method = Method::from(d).ok_or("expected a text Option combinator")?;
    let adt = &call["args"][1]["Move"]["ty"]["Untagged"]["Adt"];
    let state = index(&adt["id"])?;
    let text = evidence::Text { string, view };
    let closure = evidence::check_in(t, state, caller, Some(text))?;
    if !matches!(method, Method::Map | Method::UnwrapOrElse | Method::SomeAnd)
        || caller["def_id"] != owner
        || d["def_id"] != target
        || closure.fields.len() != usize::from(method == Method::SomeAnd)
        || !adt["builtin"].is_null()
        || !regions(&adt["generics"], closure.lifetimes, bound)
    {
        return Err("invalid text Option closure".into());
    }
    identity::check(t, d, method, site, state, &closure, bound)?;
    Ok(closure.method)
}
