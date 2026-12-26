//! A concrete RustCall argument pack is consumed exactly once. After moving
//! the String out of its tuple the ordinary immutable text state machine
//! checks calls, reborrows and drops, including the nested cleanup path.
use super::*;
use crate::scalar_core::owned_text::projected_mut::schedule::shared_str_copy;

fn captured(state: &State<'_>, step: &Value, slot: usize) -> Result<()> {
    let copy = &step["Assign"][1]["Use"][0]["Copy"];
    let ty = &copy[0]["ty"];
    let outer = &copy[0]["kind"]["Projection"][0]["ty"];
    let parts = &outer["Untagged"]["Ref"];
    state.region(&parts[0])?;
    let field = json!({"kind":{"Projection":[state.frame.place(1),{"Field":[null,0]}]},"ty":outer});
    let place = json!({"kind":{"Projection":[field,"Deref"]},"ty":ty});
    if !state.live.contains(&1)
        || !state.view(ty)
        || !state.view(&parts[1])
        || *outer != shared(parts[0].clone(), &parts[1])
        || !shared_str_copy(state.source, &copy[1], &state.view, state.bound)
        || *step
            != json!({"Assign":[state.frame.place(slot),{"Use":[{"Copy":[place,copy[1]]},"Yes"]}]})
    {
        return Err(CLOSURE.into());
    }
    Ok(())
}

pub(super) fn lower(
    calls: &Calls<'_>,
    text: &Intrinsics,
    method: usize,
    base: usize,
    some: bool,
    capture: bool,
) -> Result<Block> {
    let source = calls.state.source;
    let d = nominals::function(source, method)?;
    let f = frame(d)?;
    if d.body.as_object().is_none_or(|o| o.len() != 1)
        || f.arity != 2
        || f.locals.len() < 3 + usize::from(some)
        || !f.locals.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["borrowck_constraints"] == json!([])
                && s["drop_flag_for"] == Value::Null
        })
        || d.signature["inputs"] != json!([f.ty(1), f.ty(2)])
        || d.signature["output"] != *f.ty(0)
    {
        return Err(CLOSURE.into());
    }
    let bound = d.body["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or(CLOSURE)?;
    let mut state = State::new(
        source,
        f,
        bound,
        calls.state.view.clone(),
        calls.state.string,
    );
    state.glue = Some(text.standard_destructor(source)?);
    state.panic = calls.state.panic;
    state.live = BTreeSet::from([1, 2]);
    state.seen = state.live.clone();
    let positions = usize::from(some) + usize::from(capture);
    let parameters = (0..positions)
        .map(|i| (ValueId(base + i), Type::Str))
        .collect();
    state.value_base = base + positions;
    let Some((ret, steps)) = f.steps.split_last() else {
        return Err(CLOSURE.into());
    };
    let mut steps = steps.iter().map(|s| &s["kind"]);
    if some {
        if steps.next() != Some(&json!({"StorageLive":0}))
            || steps.next() != Some(&json!({"StorageLive":3}))
            || steps.next()
                != Some(&json!({"Assign":[f.place(3),{"Use":[{"Move":{
                "kind":{"Projection":[f.place(2),{"Field":[null,0]}]},"ty":state.string.ok_or(CLOSURE)?}},"No"]}]}))
        {
            return Err(CLOSURE.into());
        }
        state.cleanup_slots.push(3);
        state.live.extend([0, 3]);
        let value = state.emit(Operation::StringFromStr(ValueId(base)));
        state.bind(
            3,
            Binding {
                value,
                kind: Kind::String,
                owner: None,
            },
        )?;
    }
    for step in steps {
        let rhs = &step["Assign"][1];
        if rhs["Use"][0].get("Copy").is_some() {
            let slot = state.local(&step["Assign"][0])?;
            if !capture {
                return Err(CLOSURE.into());
            }
            captured(&state, step, slot)?;
            let value = ValueId(base + 1);
            state.bind(
                slot,
                Binding {
                    value,
                    kind: Kind::View,
                    owner: None,
                },
            )?;
        } else {
            state.step(step)?;
        }
    }
    if ret["kind"] != "Return"
        || !state.pending.is_empty()
        || state.live != BTreeSet::from([0])
        || state.seen.len() != f.locals.len()
    {
        return Err(CLOSURE.into());
    }
    let result = state.read(0)?;
    if result.kind != if capture { Kind::Bool } else { Kind::String } {
        return Err(CLOSURE.into());
    }
    Ok(Block {
        parameters,
        instructions: state.code,
        terminator: Terminator::Return(result.value),
    })
}
