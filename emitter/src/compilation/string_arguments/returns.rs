//! Direct immutable text results. Check the exact origin of both parts of
//! each shared view before projecting its string content across the ABI.
use super::*;
use crate::scalar_core::{RecordContext, owned_text::prefix};

const RESULT: &str = "expected an exact returned text view";
const REPLACE: &str = "expected the original str replacement and literal loans";

pub(in crate::compilation) fn literal(
    records: &RecordContext<'_>,
    step: &Value,
    dest: &Value,
    view: &Value,
) -> Result<String> {
    let raw = &step["Assign"][1]["Ref"];
    let global = &raw["place"]["kind"]["Global"]["id"];
    let metadata = &raw["ptr_metadata"];
    if *step
        != json!({"Assign":[dest,{"Ref":{"kind":"Shared","place":{"ty":view,
        "kind":{"Global":{"id":global,"generics":args(json!([]))}}},"ptr_metadata":metadata}}]})
    {
        return Err(REPLACE.into());
    }
    let loan: l::Borrow = serde_json::from_value(raw.clone()).map_err(|_| REPLACE)?;
    Ok(promoted_str::literal(&loan, records)?.to_owned())
}

fn function(operations: Vec<Operation>) -> Function {
    unary(operations, Type::String)
}

fn unary(operations: Vec<Operation>, result: Type) -> Function {
    let exit = ValueId(operations.len());
    Function {
        parameters: vec![Type::Str],
        result,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::Str)],
            instructions: operations
                .into_iter()
                .enumerate()
                .map(|(i, operation)| Instruction {
                    result: ValueId(i + 1),
                    operation,
                })
                .collect(),
            terminator: Terminator::Return(exit),
        }],
    }
}

pub(super) fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(RESULT)?;
    let steps = b["body"]["statements"].as_array().ok_or(RESULT)?;
    let s = steps.iter().map(|v| &v["kind"]).collect::<Vec<_>>();
    let raw = &slots[1]["ty"]["Untagged"]["Ref"][1];
    let str_id = raw["Untagged"]["Adt"]["id"]
        .as_u64()
        .and_then(|i| usize::try_from(i).ok())
        .ok_or(RESULT)?;
    text.standalone_text(source, str_id)?;
    let view = json!({"Untagged":{"Adt":{"id":str_id,"generics":args(json!([])),"builtin":"Str"}}});
    let shared = |r: Value| json!({"Untagged":{"Ref":[r,view,"Shared"]}});
    let body = |r: u32| shared(json!({"Body":r}));
    let arg = shared(json!({"Var":{"Free":0}}));
    let local = |i: usize| slot(i, &slots[i]);
    let live = |i: usize| json!({"StorageLive":i});
    let dead = |i: usize| json!({"StorageDead":i});
    let reborrow = |to: usize, from: usize| {
        json!({"Assign":[local(to),{"Ref":{
            "place":{"kind":{"Projection":[local(from),"Deref"]},"ty":view},
            "kind":"Shared","ptr_metadata":{"Read":{"kind":{"Projection":[local(from),"PtrMetadata"]},
                    "ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}}}
        }}]})
    };
    let mut binders = nominals::binders(true);
    // A shared input tied to the output has an invariant late binder in
    // this extraction. An owned or bool consumer has a covariant input.
    let empty = slots.len() == 5;
    let own = slots.len() == 4 && s[6].get("Call").is_some();
    if !empty && !own && slots.len() != 6 {
        binders["regions"][0]["variance"] = json!("Invariant");
    }
    let mut seen = BTreeSet::new();
    let shape = |extent: u32, types: &[Value], mutable: &[bool], out: &Value| {
        b["bound_body_regions"] == extent
            && slots.len() == types.len()
            && slots.iter().enumerate().all(|(i, t)| {
                t["index"] == i
                    && t["ty"] == types[i]
                    && t["mutable"] == mutable[i]
                    && t["borrowck_constraints"] == json!([])
                    && t.get("drop_flag_for") == Some(&Value::Null)
            })
            && d.signature == nominals::signature(&[&arg], out)
    };
    if d.body.as_object().is_none_or(|m| m.len() != 1)
        || b["locals"]["arg_count"] != 1
        || b["body"]["id"].as_u64().is_none()
        || !steps
            .iter()
            .all(|v| v["id"].as_u64().is_some_and(|n| seen.insert(n)))
        || serde_json::to_value(&d.generics).ok() != Some(binders)
    {
        return Err(RESULT.into());
    }
    // StringFromStr projects immutable content. No reference or lifetime
    // escapes as an unvalidated public Core result.
    let input = ValueId(0);
    if own || empty {
        let output = &slots[0]["ty"];
        let (at, region, target, consume, after) = if empty {
            if *output != json!({"Untagged":{"Scalar":"Bool"}})
                || !shape(
                    13,
                    &[output.clone(), body(1), body(2), body(3), body(4)],
                    &[true, false, true, false, true],
                    output,
                )
            {
                return Err(RESULT.into());
            }
            (5, 8, 3, 8, 12)
        } else {
            checked_string(source, text, output)?;
            if !shape(
                14,
                &[output.clone(), body(4), body(5), body(6)],
                &[true, false, true, true],
                output,
            ) {
                return Err(RESULT.into());
            }
            (4, 10, 2, 6, 1)
        };
        // The two calls have independent cleanup paths. Only the input
        // argument is retired on either unwind, and neither path returns.
        let mut blocks = BTreeSet::from([b["body"]["id"].as_u64().ok_or(RESULT)?]);
        let mut check = |step: &Value,
                         region: u32,
                         from: usize,
                         to: usize|
         -> Result<l::CallStatement> {
            let invoke = &step["Call"];
            let call: l::CallStatement =
                serde_json::from_value(invoke.clone()).map_err(|_| RESULT)?;
            let l::Function::Regular(ptr) = &call.call.func;
            let l::FunctionKind::Fun(id) = ptr.kind;
            nominals::function(source, id)?;
            let cleanup = &invoke["on_unwind"];
            let unwind = cleanup["statements"].as_array().ok_or(RESULT)?;
            let expected = json!({"Call":{"call":{
                "func":{"Regular":{"kind":{"Fun":id},"generics":args(json!([{"Body":region}]))}},
                "args":[{"Move":local(from)}],"safety":"Inherit"},"dest":local(to),"on_unwind":cleanup}});
            if *step != expected
                || !blocks.insert(cleanup["id"].as_u64().ok_or(RESULT)?)
                || !unwind
                    .iter()
                    .all(|v| v["id"].as_u64().is_some_and(|n| seen.insert(n)))
                || unwind
                    .iter()
                    .map(|v| &v["kind"])
                    .ne([&dead(1), &json!("UnwindResume")])
            {
                return Err(RESULT.into());
            }
            Ok(call)
        };
        let trim = check(s[at], region, target + 1, target)?;
        let consumer = check(s[consume], after, 2, 0)?;
        let mut expected = vec![live(0), live(2), live(3)];
        if empty {
            expected.push(live(4));
        }
        expected.extend([reborrow(target + 1, 1), s[at].clone()]);
        if empty {
            expected.push(reborrow(2, 3));
        }
        expected.extend([dead(target + 1), s[consume].clone()]);
        if empty {
            expected.push(dead(3));
        }
        expected.extend([dead(2), dead(1), json!("Return")]);
        if s.iter().copied().ne(expected.iter())
            || text.validate_str_method(&trim, true)? != Some(Method::Trim)
        {
            return Err(RESULT.into());
        }
        let (result, op) = if empty {
            if text.validate_str_method(&consumer, true)? != Some(Method::IsEmpty) {
                return Err(RESULT.into());
            }
            (Type::Bool, Operation::StrIsEmpty(ValueId(1)))
        } else {
            if !text.validate_from_str_call(&consumer, true)? {
                return Err(RESULT.into());
            }
            (Type::String, Operation::StringFromStr(ValueId(1)))
        };
        return Ok(unary(vec![Operation::StrTrim(input), op], result));
    }
    if slots.len() == 2 {
        let copy = &s[1]["Assign"][1]["Use"][0]["Copy"][1];
        let assign = json!({"Assign":[local(0),{"Use":[{"Copy":[local(1),copy]},"Yes"]}]});
        if !shape(6, &[body(1), body(2)], &[true, false], &arg)
            || s != [&live(0), &assign, &dead(1), &json!("Return")]
            || !shared_str_copy(source, copy, &view, 6)
            || copy["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0] != json!({"Body":5})
            || copy["Untagged"]["trait_decl_ref"]["generics"]["types"][0]["Untagged"]["Ref"][0]
                != json!({"Body":4})
        {
            return Err(RESULT.into());
        }
        return Ok(function(vec![Operation::StringFromStr(input)]));
    }
    let trim = slots.len() == 4;
    let call_at = if trim { 4 } else { 9 };
    let invoke = &s[call_at]["Call"];
    let call: l::CallStatement = serde_json::from_value(invoke.clone()).map_err(|_| RESULT)?;
    let l::Function::Regular(target) = &call.call.func;
    let l::FunctionKind::Fun(id) = target.kind;
    nominals::function(source, id)?;
    let cleanup = &invoke["on_unwind"];
    let unwind = cleanup["statements"].as_array().ok_or(RESULT)?;
    let expected = if trim {
        vec![dead(1), json!("UnwindResume")]
    } else {
        vec![dead(1), dead(5), json!("UnwindResume")]
    };
    if cleanup["id"].as_u64().is_none()
        || cleanup["id"] == b["body"]["id"]
        || !unwind
            .iter()
            .all(|v| v["id"].as_u64().is_some_and(|n| seen.insert(n)))
        || unwind.iter().map(|v| &v["kind"]).ne(expected.iter())
    {
        return Err(RESULT.into());
    }
    let moved = |i| json!({"Move":local(i)});
    let call_step = |generics: Value, operands: Vec<Value>, to| {
        json!({"Call":{"call":{
        "func":{"Regular":{"kind":{"Fun":id},"generics":generics}},
        "args":operands,"safety":"Inherit"},"dest":local(to),"on_unwind":cleanup}})
    };
    if trim {
        let invoke = call_step(args(json!([{"Body":8}])), vec![moved(3)], 2);
        if !shape(
            9,
            &[body(1), body(2), body(3), body(4)],
            &[true, false, false, true],
            &arg,
        ) || s
            != [
                &live(0),
                &live(2),
                &live(3),
                &reborrow(3, 1),
                &invoke,
                &reborrow(0, 2),
                &dead(3),
                &dead(2),
                &dead(1),
                &json!("Return"),
            ]
            || text.validate_str_method(&call, true)? != Some(Method::Trim)
        {
            return Err(RESULT.into());
        }
        return Ok(function(vec![
            Operation::StrTrim(input),
            Operation::StringFromStr(ValueId(1)),
        ]));
    }
    let output = &slots[0]["ty"];
    checked_string(source, text, output)?;
    let owned = output["Untagged"]["Adt"]["id"]
        .as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(REPLACE)?;
    let actual = &invoke["call"]["func"]["Regular"]["generics"];
    let invoke = call_step(
        json!(target.generics),
        vec![moved(2), moved(5), moved(3)],
        0,
    );
    if !shape(
        28,
        &[output.clone(), body(1), body(2), body(3), body(4), body(27)],
        &[true, false, true, true, false, true],
        output,
    ) || s
        != [
            &live(0),
            &live(2),
            &reborrow(2, 1),
            &live(3),
            &live(4),
            s[5],
            &reborrow(3, 4),
            &live(5),
            s[8],
            &invoke,
            &dead(4),
            &dead(3),
            &dead(2),
            &dead(1),
            &dead(5),
            &json!("Return"),
        ]
        || actual["regions"] != json!([{"Body":25},{"Body":26}])
        || actual["types"] != json!([body(13)])
    {
        return Err(REPLACE.into());
    }
    prefix::direct_replace(source, target, str_id, owned, 28)?;
    let mut records = RecordContext {
        shared_profile: Some(source.translated.pointer_width()?),
        ..RecordContext::default()
    };
    for (i, global) in source.translated.global_decls.iter().enumerate() {
        if let Some(g) = global {
            if i != g.def_id {
                return Err(REPLACE.into());
            }
            records.promoted_globals.insert(i, g);
        }
    }
    let replacement = literal(&records, s[5], &local(4), &view)?;
    let pattern = literal(&records, s[8], &local(5), &view)?;
    Ok(function(vec![
        Operation::Literal(core_ir::Value::Str(replacement.into())),
        Operation::Literal(core_ir::Value::Str(pattern.into())),
        Operation::StrReplace {
            text: input,
            pattern: ValueId(2),
            replacement: ValueId(1),
        },
    ]))
}
