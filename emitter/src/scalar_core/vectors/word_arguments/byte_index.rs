//! Widen a checked byte read after the original usize index operation.
use super::*;

pub(super) fn read(
    source: &l::Source,
    d: &l::Declaration,
    frame: &Frame<'_>,
    steps: &[&Value],
) -> Result<Action> {
    let arg = loan(&frame.vector, json!({"Var":{"Free":0}}), "Shared");
    let types = [
        word(),
        loan(&frame.vector, json!({"Body":1}), "Shared"),
        word(),
        frame.element.clone(),
        loan(&frame.element, json!({"Body":3}), "Shared"),
        loan(&frame.vector, json!({"Body":4}), "Shared"),
        size(),
        word(),
    ];
    check_layout(
        d,
        &types,
        &[true, false, false, true, true, true, true, true],
        9,
        nominals::signature(&[&arg, &word()], &word()),
        true,
    )?;
    let local = |i| slot(i, &types[i]);
    let deref = |i, ty: &Value| json!({"kind":{"Projection":[local(i),"Deref"]},"ty":ty});
    let unit =
        &steps.get(4).ok_or(FLOW)?["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
    if !canonical_unit(source, unit) {
        return Err(FLOW.into());
    }
    let invoke = *steps.get(10).ok_or(FLOW)?;
    let site = IndexSite {
        element: &frame.element,
        region: 8,
        cleanup: None,
        operand: IndexOperand::Paired {
            widened: Some(6),
            result: None,
        },
    };
    frame.index_site(invoke, site, local(5), local(4))?;
    let expected = [
        live(0),
        live(3),
        live(4),
        live(5),
        borrowed(local(5), deref(1, &frame.vector), "Shared", unit),
        live(6),
        live(7),
        copied(local(7), local(2), &readonly_host_leaf::copy_u32(source)?),
        json!({"Assign":[local(6),{"UnaryOp":[{"Cast":types[6]["Untagged"]},{"Move":local(7)}]}]}),
        dead(7),
        invoke.clone(),
        copied(
            local(3),
            deref(4, &frame.element),
            &readonly_host_leaf::copy_u8(source)?,
        ),
        dead(6),
        dead(5),
        json!({"Assign":[local(0),{"UnaryOp":[{"Cast":types[0]["Untagged"]},{"Move":local(3)}]}]}),
        dead(3),
        dead(4),
        dead(2),
        dead(1),
        json!("Return"),
    ];
    if steps.iter().copied().ne(&expected) {
        return Err(FLOW.into());
    }
    Ok(Action::ReadWidenedArgument)
}
