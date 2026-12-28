//! A single pop through a mutable, borrowed vector. The Some arm copies
//! the byte and widens it to u32. Only the None arm reaches the fallback.
use super::super::length::{StandardVecMethod, check_standard_vec_method, vector_allocator};
use super::*;

/// Check the resolved standard pop method independently of whether
/// the caller owns the vector or mutably borrows it.
pub(super) fn function(
    source: &l::Source,
    intrinsics: &Intrinsics,
    call: &Value,
    element: &Value,
    option: usize,
    region: usize,
) -> Result<Value> {
    let target = call["call"]["func"]["Regular"]["kind"]["Fun"]
        .as_u64()
        .and_then(|id| usize::try_from(id).ok())
        .ok_or(CALL)?;
    let decl = nominals::function(source, target)?;
    if decl.item_meta.diagnostic_item != "vec_pop"
        || decl.item_meta.lang_item.is_some()
        || !decl.item_meta.attr_info.public
        || decl.item_meta.opacity != "Foreign"
    {
        return Err(CALL.into());
    }
    check_standard_vec_method(
        intrinsics.vector.ok_or(CALL)?,
        decl,
        StandardVecMethod::Pop(option),
    )?;
    let alloc = vector_allocator(intrinsics.global_allocator.ok_or(CALL)?);
    Ok(
        json!({"Regular":{"kind":{"Fun":target},"generics":{"regions":[{"Body":region}],
        "types":[element,alloc],"const_generics":[],"trait_refs":[]}}}),
    )
}

pub(super) fn action(
    source: &l::Source,
    d: &l::Declaration,
    frame: &Frame<'_>,
    steps: &[&Value],
) -> Result<Action> {
    let option = l::option_schema::identify(source)?.ok_or(ROOT)?;
    let element = scalar(Element::U8);
    if frame.args != 1 || frame.element != element {
        return Err(ROOT.into());
    }
    let payload = json!({"Untagged":{"Adt":{"id":option,"generics":super::super::args(element.clone()),"builtin":null}}});
    let arg = loan(&frame.vector, json!({"Var":{"Free":0}}), "Mut");
    let types = [
        word(),
        loan(&frame.vector, json!({"Body":1}), "Mut"),
        payload,
        loan(&frame.vector, json!({"Body":2}), "Mut"),
        element.clone(),
        element.clone(),
    ];
    check_layout(
        d,
        &types,
        &[true, false, true, true, false, true],
        7,
        nominals::signature(&[&arg], &word()),
        true,
    )?;
    let local = |i| slot(i, &types[i]);
    let [_, _, _, borrow, invoke, _, select, absent, _, _, _] = steps else {
        return Err(FLOW.into());
    };
    let unit = &borrow["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
    if !canonical_unit(source, unit) {
        return Err(FLOW.into());
    }
    let call = &invoke["Call"];
    let func = function(source, frame.intrinsics, call, &element, option, 6)?;
    if **invoke
        != json!({"Call":{"call":{"func":func,"args":[{"Move":local(3)}],"safety":"Inherit"},
        "dest":local(2),"on_unwind":call["on_unwind"]}})
    {
        return Err(CALL.into());
    }
    frame.on_failure(call, None)?;
    let branches = &select["Switch"]["branches"];
    let [none, some] = branches.as_array().ok_or(FLOW)?.as_slice() else {
        return Err(FLOW.into());
    };
    let tag = |n: usize| {
        json!({"Untagged":{"kind":{"Discriminant":[types[2]["Untagged"]["Adt"],n]},
            "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}})
    };
    let copy = witness(source, Element::U8)?;
    let field = json!({"kind":{"Projection":[local(2),{"Field":[1,0]}]},"ty":element});
    let present = [
        live(4),
        copied(local(4), field, &copy),
        live(5),
        copied(local(5), local(4), &copy),
        json!({"Assign":[local(0),{"UnaryOp":[{"Cast":types[0]["Untagged"]},{"Move":local(5)}]}]}),
        dead(5),
        dead(4),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if !kinds(none)?.is_empty() || kinds(some)?.into_iter().ne(&present) {
        return Err(FLOW.into());
    }
    let default = absent["Assign"][1]["Use"][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
        [1]
    .as_str()
    .and_then(|digits| digits.parse::<u32>().ok())
    .ok_or(FLOW)?;
    let constant = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",default.to_string()]}},"ty":word()}}});
    let deref = json!({"kind":{"Projection":[local(1),"Deref"]},"ty":frame.vector});
    let expected = [
        live(0),
        live(2),
        live(3),
        borrowed(local(3), deref, "TwoPhaseMut", unit),
        (*invoke).clone(),
        dead(3),
        json!({"Switch":{"data":{"scrutinee":{"Discriminant":local(2)},
           "branches":[[tag(0),0],[tag(1),1]],"fallback":null},"branches":branches}}),
        json!({"Assign":[local(0),{"Use":[constant,"Yes"]}]}),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if steps.iter().copied().ne(&expected) {
        return Err(FLOW.into());
    }
    Ok(Action::PopOrWord(default))
}
