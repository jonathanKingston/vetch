//! Audit the pure prefix of a public dispatch. Successful arms remain unvalidated.
#![allow(dead_code)] // No frontend admits a root from this witness alone.

pub(crate) mod direct_arms;
pub(crate) mod nominals;
pub(crate) mod writes;

/// The same declaration, trait, constructor and identity-conversion proof
/// is needed for each checked selector in a text update.
pub(crate) fn checked_tags(
    source: &l::Source,
    callee: l::Id,
    unit: &Value,
    result: &Value,
    action: &Value,
    copy: &Value,
) -> Result<(l::Id, BTreeMap<l::Id, u32>)> {
    nominals::unit(source, unit)?;
    nominals::conversion(source, callee, unit, result, action, copy)
}

use super::{Result, l, readonly_host_leaf, wire_views};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const ROOT: &str = "dispatch prefix requires a public mutable product and two u32 inputs";
const FLOW: &str = "dispatch prefix requires the original constructor and ordered scalar sources";
const UNWIND: &str = "dispatch prefix refuses altered unwind cleanup";
const REJECT: &str = "dispatch prefix requires an effect-free unknown-action return";
const ARMS: &str = "dispatch prefix requires exhaustive distinct arms and private selector locals";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Prefix {
    pub(crate) function: l::Id,
    pub(crate) record: l::Id,
    pub(crate) receiver: l::Id,
    pub(crate) receiver_region: l::Id,
    pub(crate) code: l::Id,
    pub(crate) handle: l::Id,
    pub(crate) event: l::Id,
    pub(crate) event_nominal: l::Id,
    pub(crate) event_field: usize,
    pub(crate) constructor: l::Id,
    pub(crate) constructor_call: l::Id,
    pub(crate) conversion: l::Id,
    pub(crate) conversion_call: l::Id,
    pub(crate) result_match: l::Id,
    pub(crate) success_move: l::Id,
    pub(crate) rejection_return: l::Id,
    pub(crate) action_nominal: l::Id,
    pub(crate) dispatch: l::Id,
    pub(crate) arms: Vec<Arm>,
}

/// Original positions only. A later pass must check all effects and loans
/// within the corresponding structured block before admitting that body.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Arm {
    pub(crate) tag: u32,
    pub(crate) branch: usize,
    pub(crate) block: l::Id,
    pub(crate) statements: Vec<l::Id>,
}

fn id(value: &Value) -> Option<l::Id> {
    value.as_u64()?.try_into().ok()
}

fn identity(node: &Value) -> Result<l::Id> {
    id(&node["id"]).ok_or("dispatch prefix requires original LLBC site IDs".into())
}

fn distinct(identities: impl IntoIterator<Item = l::Id>, reason: &str) -> Result<()> {
    let mut seen = BTreeSet::new();
    if identities.into_iter().all(|id| seen.insert(id)) {
        Ok(())
    } else {
        Err(reason.into())
    }
}

fn statements(block: &Value) -> Result<&[Value]> {
    block["statements"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(FLOW.into())
}

fn u32_type() -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}

fn live(statement: &Value) -> Result<l::Id> {
    let local = id(&statement["kind"]["StorageLive"]).ok_or(FLOW)?;
    if lifetime(statement, "StorageLive", local) {
        Ok(local)
    } else {
        Err(FLOW.into())
    }
}

fn lifetime(statement: &Value, op: &str, local: l::Id) -> bool {
    statement["kind"] == json!({op:local})
}

fn retirement(steps: &[Value], locals: &[l::Id], exit: &str) -> bool {
    let Some((last, deaths)) = steps.split_last() else {
        return false;
    };
    last["kind"] == exit
        && deaths.len() == locals.len()
        && deaths
            .iter()
            .zip(locals)
            .all(|(step, &local)| lifetime(step, "StorageDead", local))
}

struct Scope<'a> {
    locals: BTreeMap<l::Id, &'a Value>,
    region_count: u64,
    steps: &'a [Value],
}

impl<'a> Scope<'a> {
    fn parse(declaration: &'a l::Declaration, args: usize) -> Result<Self> {
        let body = &declaration.body["Structured"];
        if declaration
            .body
            .as_object()
            .is_none_or(|body| body.len() != 1)
            || id(&body["locals"]["arg_count"]) != Some(args)
        {
            return Err(FLOW.into());
        }
        let mut locals = BTreeMap::new();
        for local in body["locals"]["locals"].as_array().ok_or(FLOW)? {
            if locals
                .insert(id(&local["index"]).ok_or(FLOW)?, &local["ty"])
                .is_some()
            {
                return Err(FLOW.into());
            }
        }
        Ok(Self {
            locals,
            region_count: body["bound_body_regions"].as_u64().ok_or(FLOW)?,
            steps: statements(&body["body"])?,
        })
    }

    fn ty(&self, local: l::Id) -> Result<&Value> {
        self.locals.get(&local).copied().ok_or(FLOW.into())
    }

    fn place(&self, local: l::Id) -> Result<Value> {
        Ok(json!({"kind":{"Local":local},"ty":self.ty(local)?}))
    }

    fn copy(&self, local: l::Id, witness: &Value) -> Result<Value> {
        Ok(json!({"Copy":[self.place(local)?,witness]}))
    }

    fn aggregate(&self, ty: &Value, tag: Option<l::Id>, fields: &[Value]) -> Value {
        json!({"Aggregate":[{"Adt":[ty["Untagged"]["Adt"],tag,null]},fields]})
    }

    fn call(&self, site: &Value, arg: l::Id, dest: l::Id) -> Result<l::Id> {
        let call = &site["kind"]["Call"];
        let target = id(&call["call"]["func"]["Regular"]["kind"]["Fun"]).ok_or(FLOW)?;
        if site["kind"].as_object().is_none_or(|o| o.len() != 1)
            || call["call"]
                != json!({"func":{"Regular":{"kind":{"Fun":target},
                "generics":nominals::arguments(&[])}},"args":[{"Move":self.place(arg)?}],"safety":"Inherit"})
            || call["dest"] != self.place(dest)?
        {
            return Err(FLOW.into());
        }
        if !retirement(
            statements(&call["on_unwind"]).map_err(|_| UNWIND)?,
            &[3, 2, 1],
            "UnwindResume",
        ) {
            return Err(UNWIND.into());
        }
        Ok(target)
    }
}

pub(crate) fn check(source: &l::Source, root: &l::Declaration) -> Result<Prefix> {
    if source.charon_version != "0.1.343"
        || source.translated.preset != "Aeneas"
        || source.has_errors
        || !std::ptr::eq(root, nominals::function(source, root.def_id)?)
        || !nominals::closed_local(root)
        || !root.item_meta.attr_info.public
        || root.src != "Normal"
        || serde_json::to_value(&root.generics).ok() != Some(nominals::binders(true))
    {
        return Err(ROOT.into());
    }
    source.translated.pointer_width()?;
    let scope = Scope::parse(root, 3)?;
    let unit = scope.ty(0)?;
    let [receiver_region, receiver, mode] = scope.ty(1)?["Untagged"]["Ref"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(ROOT)?
    else {
        return Err(ROOT.into());
    };
    let region = id(&receiver_region["Body"]).ok_or(ROOT)?;
    if mode != "Mut"
        || !wire_views::body_region(receiver_region, scope.region_count)
        || *scope.ty(1)? != json!({"Untagged":{"Ref":[receiver_region,receiver,"Mut"]}})
        || root.signature
            != nominals::signature(
                &[
                    &json!({"Untagged":{"Ref":[{"Var":{"Free":0}},receiver,"Mut"]}}),
                    &u32_type(),
                    &u32_type(),
                ],
                unit,
            )
    {
        return Err(ROOT.into());
    }
    nominals::unit(source, unit)?;
    let (record, _) = nominals::product(source, receiver)?;
    let [
        ret,
        event_live,
        handle_live,
        handle_copy,
        constructor_call,
        handle_done,
        event_read,
        result_live,
        code_live,
        code_copy,
        conversion_call,
        code_done,
        result_match,
        action_live,
        success_move,
        result_done,
        dispatch,
        exit @ ..,
    ] = scope.steps
    else {
        return Err(FLOW.into());
    };
    let (event, handle_tmp, result, code_tmp, action) = (
        live(event_live)?,
        live(handle_live)?,
        live(result_live)?,
        live(code_live)?,
        live(action_live)?,
    );
    distinct(
        [0, 1, 2, 3, event, handle_tmp, result, code_tmp, action],
        FLOW,
    )?;
    let copy = readonly_host_leaf::copy_u32(source)?;
    let result_type = scope.ty(result)?;
    let action_type = scope.ty(action)?;
    let event_type = scope.ty(event)?;
    let primitive = u32_type();
    if [2, 3, handle_tmp, code_tmp]
        .into_iter()
        .any(|local| scope.ty(local) != Ok(&primitive))
        || !lifetime(ret, "StorageLive", 0)
        || handle_copy["kind"]
            != json!({"Assign":[scope.place(handle_tmp)?,{"Use":[scope.copy(3,&copy)?,"Yes"]}]})
        || !lifetime(handle_done, "StorageDead", handle_tmp)
        || event_read["kind"] != json!({"Borrowck":{"FakeRead":scope.place(event)?}})
        || code_copy["kind"]
            != json!({"Assign":[scope.place(code_tmp)?,{"Use":[scope.copy(2,&copy)?,"Yes"]}]})
        || !lifetime(code_done, "StorageDead", code_tmp)
        || success_move["kind"]
            != json!({"Assign":[scope.place(action)?,{"Use":[{"Move":{
            "kind":{"Projection":[scope.place(result)?,{"Field":[0,0]}]},"ty":action_type}},"Yes"]}]})
        || !lifetime(result_done, "StorageDead", result)
        || !retirement(exit, &[action, event, 3, 2, 1], "Return")
    {
        return Err(FLOW.into());
    }
    let constructor = scope.call(constructor_call, handle_tmp, event)?;
    let event_nominal = nominals::event_constructor(source, constructor, event_type, &copy)?;
    let conversion = scope.call(conversion_call, code_tmp, result)?;
    let (action_nominal, variants) =
        nominals::conversion(source, conversion, unit, result_type, action_type, &copy)?;

    let rejection_return = rejected(result_match, &scope, result, event, unit)?;
    let arms = inventory(
        dispatch,
        &scope.place(action)?,
        action_type,
        variants,
        &[handle_tmp, result, code_tmp, action],
    )?;
    distinct(
        scope
            .steps
            .iter()
            .map(identity)
            .collect::<Result<Vec<_>>>()?,
        FLOW,
    )?;
    Ok(Prefix {
        function: root.def_id,
        record: record.def_id,
        receiver: 1,
        receiver_region: region,
        code: 2,
        handle: 3,
        event,
        event_nominal,
        event_field: 0,
        constructor,
        constructor_call: identity(constructor_call)?,
        conversion,
        conversion_call: identity(conversion_call)?,
        result_match: identity(result_match)?,
        success_move: identity(success_move)?,
        rejection_return,
        action_nominal,
        dispatch: identity(dispatch)?,
        arms,
    })
}

fn rejected(
    site: &Value,
    scope: &Scope<'_>,
    result: l::Id,
    event: l::Id,
    unit: &Value,
) -> Result<l::Id> {
    let data = &site["kind"]["Switch"];
    let [ok, error] = data["branches"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(REJECT)?
    else {
        return Err(REJECT.into());
    };
    let expected = json!({"scrutinee":{"Discriminant":scope.place(result)?},"branches":[[
        {"Untagged":{"kind":{"Discriminant":[scope.ty(result)?["Untagged"]["Adt"],0]},
         "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}},0]],"fallback":1});
    let [retire, returned, exit @ ..] = statements(error).map_err(|_| REJECT)? else {
        return Err(REJECT.into());
    };
    if site["kind"].as_object().is_none_or(|o| o.len() != 1)
        || data["data"] != expected
        || !statements(ok).map_err(|_| REJECT)?.is_empty()
        || !lifetime(retire, "StorageDead", result)
        || returned["kind"] != json!({"Assign":[scope.place(0)?,scope.aggregate(unit,None,&[])]})
        || !retirement(exit, &[event, 3, 2, 1], "Return")
    {
        return Err(REJECT.into());
    }
    identity(exit.last().ok_or(REJECT)?)
}

fn inventory(
    site: &Value,
    selector: &Value,
    action: &Value,
    variants: BTreeMap<l::Id, u32>,
    scratch: &[l::Id],
) -> Result<Vec<Arm>> {
    fn extra_use(node: &Value, scratch: &[l::Id]) -> bool {
        match node {
            Value::Object(fields) => fields.iter().any(|(key, value)| {
                id(value).is_some_and(|local| match key.as_str() {
                    "Local" => scratch.contains(&local) || matches!(local, 2 | 3),
                    "StorageLive" => scratch.contains(&local) || matches!(local, 1..=3),
                    "StorageDead" => scratch.contains(&local),
                    _ => false,
                }) || extra_use(value, scratch)
            }),
            Value::Array(items) => items.iter().any(|item| extra_use(item, scratch)),
            _ => false,
        }
    }

    let switch = &site["kind"]["Switch"];
    let labels = switch["data"]["branches"].as_array().ok_or(ARMS)?;
    let blocks = switch["branches"].as_array().ok_or(ARMS)?;
    if site["kind"].as_object().is_none_or(|o| o.len() != 1)
        || switch["data"]["scrutinee"] != json!({"Discriminant":selector})
        || switch["data"].get("fallback") != Some(&Value::Null)
        || labels.len() != variants.len()
        || blocks.len() != variants.len()
    {
        return Err(ARMS.into());
    }
    let arms = labels.iter().map(|label| {
        let [tag, branch] = label.as_array().map(Vec::as_slice).ok_or(ARMS)?
        else { return Err(ARMS.into()); };
        let branch = id(branch).ok_or(ARMS)?;
        let variant = id(&tag["Untagged"]["kind"]["Discriminant"][1]).ok_or(ARMS)?;
        let block = blocks.get(branch).ok_or(ARMS)?;
        if *tag != json!({"Untagged":{"kind":{"Discriminant":[action["Untagged"]["Adt"],variant]},"ty":u32_type()}})
            || extra_use(block, scratch)
        {
            return Err(ARMS.into());
        }
        Ok(Arm {
            tag: *variants.get(&variant).ok_or(ARMS)?,
            branch,
            block: identity(block)?,
            statements: statements(block).map_err(|_| ARMS)?.iter().map(identity).collect::<Result<_>>()?,
        })
    }).collect::<Result<Vec<_>>>()?;
    distinct(arms.iter().map(|arm| arm.tag as usize), ARMS)?;
    distinct(arms.iter().map(|arm| arm.branch), ARMS)?;
    distinct(arms.iter().map(|arm| arm.block), ARMS)?;
    distinct(
        arms.iter().flat_map(|arm| arm.statements.iter().copied()),
        ARMS,
    )?;
    Ok(arms)
}

#[cfg(test)]
mod tests;
