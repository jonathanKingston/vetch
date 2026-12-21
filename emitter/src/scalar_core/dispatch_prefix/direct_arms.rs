//! Original event-arm loans and calls. A callee body or an inline arm must
//! still be independently checked before external dispatch can be emitted.
#![allow(dead_code)] // Enrolled by the composed external event plan.
use super::*;
use std::collections::BTreeMap;

const SHAPE: &str = "direct event arm requires its original scoped App and Event arguments";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Direct {
    pub(crate) declaration: l::Id,
    pub(crate) statement: l::Id,
    pub(crate) literal: Option<bool>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Dispatch {
    pub(crate) prefix: Prefix,
    pub(crate) direct: BTreeMap<u32, Direct>,
    pub(crate) inline: Vec<u32>,
}

pub(crate) fn check(source: &l::Source, root: &l::Declaration) -> Result<Dispatch> {
    let prefix = super::check(source, root)?;
    let scope = Scope::parse(root, 3)?;
    let dispatch = scope
        .steps
        .iter()
        .find(|row| row["id"] == prefix.dispatch)
        .ok_or(SHAPE)?;
    let mut direct = BTreeMap::new();
    let mut inline = vec![];
    for arm in &prefix.arms {
        let block = &dispatch["kind"]["Switch"]["branches"][arm.branch];
        let rows = statements(block)?;
        if rows.len() == 10 {
            direct.insert(arm.tag, direct_arm(source, &scope, &prefix, rows)?);
        } else {
            inline.push(arm.tag);
        }
    }
    Ok(Dispatch {
        prefix,
        direct,
        inline,
    })
}

fn direct_arm(
    source: &l::Source,
    scope: &Scope<'_>,
    prefix: &Prefix,
    rows: &[Value],
) -> Result<Direct> {
    let [
        app_live,
        app_borrow,
        forward_live,
        event_live,
        event_borrow,
        event_forward,
        call,
        forward_dead,
        app_dead,
        event_dead,
    ] = rows
    else {
        return Err(SHAPE.into());
    };
    let (app, forward, event) = (live(app_live)?, live(forward_live)?, live(event_live)?);
    distinct(
        [
            0,
            prefix.receiver,
            prefix.event,
            prefix.code,
            prefix.handle,
            app,
            forward,
            event,
        ],
        SHAPE,
    )?;
    let app_type = &scope.ty(prefix.receiver)?["Untagged"]["Ref"][1];
    let event_type = scope.ty(prefix.event)?;
    let deref =
        |reference: Value, ty: &Value| json!({"kind":{"Projection":[reference,"Deref"]},"ty":ty});
    let unit = scope.ty(0)?;
    let loan = |row: &Value, dst: l::Id, origin: Value, ty: &Value, mode, action| -> Result<u64> {
        let destination = scope.place(dst)?;
        let r = &destination["ty"]["Untagged"]["Ref"][0];
        if !wire_views::body_region(r, scope.region_count)
            || destination["ty"] != json!({"Untagged":{"Ref":[r,ty,mode]}})
            || row["kind"]
                != json!({"Assign":[destination,{"Ref":{
                    "place":origin,"kind":action,
                    "ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}
                }}]})
        {
            return Err(SHAPE.into());
        }
        r["Body"].as_u64().ok_or(SHAPE.into())
    };
    let app_region = loan(
        app_borrow,
        app,
        deref(scope.place(prefix.receiver)?, app_type),
        app_type,
        "Mut",
        "TwoPhaseMut",
    )?;
    let event_region = loan(
        event_borrow,
        event,
        scope.place(prefix.event)?,
        event_type,
        "Shared",
        "Shared",
    )?;
    let forward_region = loan(
        event_forward,
        forward,
        deref(scope.place(event)?, event_type),
        event_type,
        "Shared",
        "Shared",
    )?;
    if BTreeSet::from([
        app_region,
        event_region,
        forward_region,
        prefix.receiver_region as u64,
    ])
    .len()
        != 4
        || !lifetime(forward_dead, "StorageDead", forward)
        || !lifetime(app_dead, "StorageDead", app)
        || !lifetime(event_dead, "StorageDead", event)
    {
        return Err(SHAPE.into());
    }

    let actual = &call["kind"]["Call"];
    let reference = &actual["call"]["func"]["Regular"];
    let declaration = id(&reference["kind"]["Fun"]).ok_or(SHAPE)?;
    let regions = reference["generics"]["regions"].as_array().ok_or(SHAPE)?;
    let mut args = vec![
        json!({"Move":scope.place(app)?}),
        json!({"Move":scope.place(forward)?}),
    ];
    let bool_type = json!({"Untagged":{"Scalar":"Bool"}});
    let literal = actual["call"]["args"]
        .as_array()
        .ok_or(SHAPE)?
        .get(2)
        .map(|arg| {
            arg["Const"]["Untagged"]["kind"]["Bool"]
                .as_bool()
                .ok_or(SHAPE)
        })
        .transpose()?;
    if let Some(value) = literal {
        args.push(json!({"Const":{"Untagged":{"kind":{"Bool":value},"ty":bool_type}}}));
    }
    let mut generic_args = nominals::arguments(&[]);
    generic_args["regions"] = json!(regions);
    if regions.len() != 2
        || regions[0] == regions[1]
        || regions
            .iter()
            .any(|region| !wire_views::body_region(region, scope.region_count))
        || actual["call"]
            != json!({
                "func":{"Regular":{"kind":{"Fun":declaration},"generics":generic_args}},
                "args":args,"safety":"Inherit"
            })
        || actual["dest"] != scope.place(0)?
        || !retirement(
            statements(&actual["on_unwind"])?,
            &[prefix.handle, prefix.code, prefix.receiver],
            "UnwindResume",
        )
    {
        return Err(SHAPE.into());
    }
    let callee = nominals::function(source, declaration)?;
    let app_parameter = json!({"Untagged":{"Ref":[{"Var":{"Free":0}},app_type,"Mut"]}});
    let event_parameter = json!({"Untagged":{"Ref":[{"Var":{"Free":1}},event_type,"Shared"]}});
    let mut inputs = vec![&app_parameter, &event_parameter];
    if literal.is_some() {
        inputs.push(&bool_type);
    }
    let mut binders = nominals::binders(true);
    binders["regions"][0]["index"] = json!(0);
    let mut second = binders["regions"][0].clone();
    second["index"] = json!(1);
    binders["regions"].as_array_mut().ok_or(SHAPE)?.push(second);
    if !nominals::closed_local(callee)
        || callee.src != "Normal"
        || serde_json::to_value(&callee.generics).ok() != Some(binders)
        || callee.signature != nominals::signature(&inputs, unit)
    {
        return Err(SHAPE.into());
    }
    Ok(Direct {
        declaration,
        statement: identity(call)?,
        literal,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires the unchanged full TodoMVC Charon artifact"]
    fn unchanged_direct_event_arms_bind_original_roles_and_arguments() {
        let path = std::env::var_os("LLBC_DISPATCH_PREFIX_ACTUAL").unwrap();
        let document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        let verify = |doc: &Value| {
            let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
            let root = nominals::function(&source, 110).unwrap();
            check(&source, root)
        };
        let original = verify(&document).unwrap();
        assert_eq!(
            original
                .direct
                .iter()
                .map(|(&tag, action)| (tag, action.declaration, action.literal))
                .collect::<Vec<_>>(),
            [
                (0, 103, None),
                (1, 104, None),
                (2, 105, None),
                (3, 106, None),
                (4, 107, Some(true)),
                (5, 108, None)
            ]
        );
        assert_eq!(original.inline, [6]);
        let branch =
            "/translated/fun_decls/110/Ok/body/Structured/body/statements/16/kind/Switch/branches";
        for (suffix, value) in [
            ("0/statements/1/kind/Assign/1/Ref/kind", json!("Mut")),
            (
                "1/statements/6/kind/Call/call/func/Regular/generics/regions/0/Body",
                json!(99999),
            ),
            (
                "4/statements/6/kind/Call/call/args/2/Const/Untagged/ty/Untagged/Scalar",
                json!("U32"),
            ),
            ("5/statements/7/kind/StorageDead", json!(0)),
        ] {
            let mut changed = document.clone();
            *changed.pointer_mut(&format!("{branch}/{suffix}")).unwrap() = value;
            assert!(verify(&changed).is_err(), "{suffix}");
        }
    }
}
