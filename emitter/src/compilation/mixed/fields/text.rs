//! Reserve a field before arguments are evaluated. Only content operations
//! on the original standard String may cross the reservation.
use super::*;
mod authority;
mod cleanup;

const CALL: &str = "private String field requires a checked standard call";

pub(super) fn validate_types(
    source: &l::Source,
    records: &RecordContext<'_>,
    field: &Value,
    view: &Value,
) -> Result<()> {
    crate::compilation::string_arguments::checked_string(source, &records.owned_text, field)?;
    let id = index(&view["Untagged"]["Adt"]["id"])?;
    if *view != json!({"Untagged":{"Adt":{"id":id,"generics":args(json!([])),"builtin":"Str"}}}) {
        return Err(BAD.into());
    }
    let mut text = owned_text::Intrinsics::identify(source)?;
    text.standalone_text(source, id)?;
    text.standard_destructor(source)?;
    Ok(())
}

impl Lower<'_, '_> {
    pub(super) fn reserve_view(&mut self, r: &Value) -> Result<Binding> {
        let p = &r["place"];
        if *r != json!({"kind":"Shared","place":p,"ptr_metadata":r["ptr_metadata"]}) {
            return Err(BAD.into());
        }
        let borrow: l::Borrow = serde_json::from_value(r.clone()).map_err(|_| BAD)?;
        if p["kind"].get("Global").is_some() {
            let text = promoted_str::literal(&borrow, self.records)?;
            return Ok(Binding::View(
                self.emit(c::Operation::Literal(c::Value::Str(text.into()))),
            ));
        }
        promoted_str::reborrow(&borrow)?;
        let base = &p["kind"]["Projection"][0];
        if *p != json!({"kind":{"Projection":[base,"Deref"]},"ty":self.view}) {
            return Err(BAD.into());
        }
        let value = self.get(base)?;
        if !matches!(value, Binding::View(_)) {
            return Err(BAD.into());
        }
        Ok(value)
    }

    fn append(&mut self, owner: usize, view: ValueId) -> Result<Binding> {
        let owned = self.field_value(owner)?;
        let result = self.emit(c::Operation::StringAppendStr { owned, view });
        self.values[owner] = Some(Binding::Record(Some(result)));
        Ok(Binding::Unit)
    }

    pub(super) fn call(&mut self, call: &Value) -> Result<()> {
        let func = &call["call"]["func"]["Regular"];
        let id = index(&func["kind"]["Fun"])?;
        let decl = nominals::function(self.source, id)?;
        let arguments = call["call"]["args"].as_array().ok_or(CALL)?;
        let dest = &call["dest"];
        let [krate, module, _, method] = decl.item_meta.name.as_slice() else {
            return Err(CALL.into());
        };
        if krate.ident() != Some("alloc")
            || decl.item_meta.is_local
            || decl.item_meta.is_extern
            || decl.body != "Opaque"
            || decl.item_meta.opacity != "Foreign"
            || decl.item_meta.lang_item.is_some()
        {
            return Err(CALL.into());
        }
        let method = method.ident().ok_or(CALL)?;
        let regions = func["generics"]["regions"].as_array().ok_or(CALL)?;
        if regions.len() != if method == "push_str" { 2 } else { 1 }
            || module.ident()
                != Some(if method == "to_owned" {
                    "str"
                } else {
                    "string"
                })
            || *call
                != json!({"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":args(json!(regions))}},
                       "args":arguments,"safety":"Inherit"},"dest":dest,"on_unwind":call["on_unwind"]})
        {
            return Err(CALL.into());
        }
        for r in regions {
            self.region(r)?;
        }
        self.cleanup(&call["on_unwind"], None)?;
        let value = match (method, arguments.as_slice()) {
            ("to_owned", [view]) => {
                let parsed = serde_json::from_value(call.clone()).map_err(|_| CALL)?;
                if !self
                    .records
                    .owned_text
                    .validate_from_str_call(&parsed, true)?
                {
                    return Err(CALL.into());
                }
                let Binding::View(id) = self.operand(view)? else {
                    return Err(CALL.into());
                };
                Binding::Scalar(self.emit(c::Operation::StringFromStr(id)))
            }
            ("push_str" | "push", [receiver, arg]) => {
                let literal = method == "push";
                crate::compilation::mixed::push_declaration(
                    self.source,
                    decl,
                    self.field,
                    self.view,
                    &dest["ty"],
                    literal,
                )?;
                let Binding::Field(owner, true) = self.operand(receiver)? else {
                    return Err(CALL.into());
                };
                let view = if literal {
                    let ch = arg["Const"]["Untagged"]["kind"]["Char"]
                        .as_str()
                        .ok_or(CALL)?;
                    if ch.chars().count() != 1
                        || *arg
                            != json!({"Const":{"Untagged":{"kind":{"Char":ch},"ty":{"Untagged":{"Scalar":"Char"}}}}})
                    {
                        return Err(CALL.into());
                    }
                    self.emit(c::Operation::Literal(c::Value::Str(ch.into())))
                } else {
                    let Binding::View(id) = self.operand(arg)? else {
                        return Err(CALL.into());
                    };
                    id
                };
                self.append(owner, view)?
            }
            ("add", [left, right]) => {
                owned_text::prefix::check_add(self.source, decl, self.field, self.view)?;
                let Binding::Scalar(owned) = self.operand(left)? else {
                    return Err(CALL.into());
                };
                let Binding::View(view) = self.operand(right)? else {
                    return Err(CALL.into());
                };
                Binding::Scalar(self.emit(c::Operation::StringAppendStr { owned, view }))
            }
            ("deref", [receiver]) => {
                self.deref_declaration(decl)?;
                let Binding::Field(owner, false) = self.operand(receiver)? else {
                    return Err(CALL.into());
                };
                let field = self.field_value(owner)?;
                Binding::View(self.emit(c::Operation::StringAsStr(field)))
            }
            _ => return Err(CALL.into()),
        };
        self.store(dest, value)
    }
}

pub(in crate::compilation) fn push_declaration(
    source: &l::Source,
    d: &l::Declaration,
    field: &Value,
    view: &Value,
    unit: &Value,
    literal: bool,
) -> Result<()> {
    if d.body != "Opaque"
        || d.item_meta.is_local
        || d.item_meta.is_extern
        || d.item_meta.opacity != "Foreign"
        || d.item_meta.lang_item.is_some()
        || !matches!(d.item_meta.name.as_slice(),[a,b,_,m] if a.ident()==Some("alloc") && b.ident()==Some("string") && m.ident()==Some(if literal{"push"}else{"push_str"}))
    {
        return Err(CALL.into());
    }
    nominals::unit(source, unit)?;
    let receiver = loan(field, json!({"Var":{"Free":0}}), "Mut");
    let other = if literal {
        json!({"Untagged":{"Scalar":"Char"}})
    } else {
        loan(view, json!({"Var":{"Free":1}}), "Shared")
    };
    let path =
        json!({"Impl":{"Ty":{"params":binders(0),"skip_binder":field,"kind":"InherentImplBlock"}}});
    if !matches!(&d.item_meta.name[2],l::PathPart::Other(value) if *value==path)
        || d.src != json!({"InherentImpl":{"self_ty":field}})
        || d.item_meta.diagnostic_item
            != if literal {
                Value::Null
            } else {
                json!("string_push_str")
            }
        || json!(d.generics) != binders(if literal { 1 } else { 2 })
        || d.signature != nominals::signature(&[&receiver, &other], unit)
    {
        return Err(CALL.into());
    }
    Ok(())
}
