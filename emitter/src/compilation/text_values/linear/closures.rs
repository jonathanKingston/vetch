//! Private Option<String> producers and FnOnce consumers. A constructor
//! returns None on empty input, or moves an owned snapshot into Some. Use
//! the original branch for the two closure paths and erase only that local
//! Option. Borrowed captures never become runtime function values.
use super::*;
use crate::scalar_core::{optional_drops, owned_text::view::method::Method};
use core_ir::{BlockId, Edge};
mod body;

const SOURCE: &str = "expected an empty test and an owned text Option";
const CALL: &str = "invalid owned text Option combinator";
const CLOSURE: &str = "invalid owned text closure body";

pub(in crate::compilation::text_values) fn candidate(
    source: &l::Source,
    d: &l::Declaration,
) -> bool {
    let Some(steps) = d.body["Structured"]["body"]["statements"].as_array() else {
        return false;
    };
    let Ok(sig) = serde_json::from_value::<l::Signature>(d.signature.clone()) else {
        return false;
    };
    if sig.inputs.is_empty()
        || !sig
            .inputs
            .iter()
            .all(|t| crate::scalar_core::promoted_str::shared_ref(t.get()))
    {
        return false;
    }
    steps.iter().any(|s| {
        let t = &s["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"];
        let Some(Some(method)) = id(t).ok().and_then(|i| source.translated.fun_decls.get(i)) else {
            return false;
        };
        matches!(method.item_meta.name.as_slice(),[a,b,_,name]
          if a.ident()==Some("core") && b.ident()==Some("option")
          && matches!(name.ident(),Some("unwrap_or_else"|"is_some_and")))
    })
}

fn frame(d: &l::Declaration) -> Result<Frame<'_>> {
    let body = &d.body["Structured"];
    Ok(Frame {
        locals: body["locals"]["locals"].as_array().ok_or(SOURCE)?,
        steps: body["body"]["statements"].as_array().ok_or(SOURCE)?,
        arity: id(&body["locals"]["arg_count"])?,
    })
}

fn parameters<'a>(state: &mut State<'a>) -> Result<()> {
    for n in 1..=state.frame.arity {
        state.live.insert(n);
        state.bind(
            n,
            Binding {
                value: ValueId(n - 1),
                kind: Kind::View,
                owner: None,
            },
        )?;
    }
    Ok(())
}

fn argument(state: &mut State<'_>, step: usize, dest: usize, kind: Kind) -> Result<ValueId> {
    let frame = state.frame;
    let rhs = &frame.step(step)["Assign"][1];
    if !state.live.insert(dest) || !frame.assign(step, dest, rhs.clone()) {
        return Err(SOURCE.into());
    }
    let v = state.assign(rhs)?;
    state.bind(dest, v)?;
    if v.kind != kind || v.value.0 >= state.frame.arity {
        return Err(SOURCE.into());
    }
    // The corresponding call consumes the argument. A subsequent loan
    // must originate at a live parameter, never the dead temporary.
    state.live.remove(&dest);
    state.values.remove(&dest);
    Ok(v.value)
}

fn unary(generics: &Value, state: &State<'_>) -> Result<usize> {
    let r = &generics["regions"][0];
    let mut expected = args(&[]);
    expected["regions"] = json!([r]);
    if *generics != expected {
        return Err(SOURCE.into());
    }
    state.region(r)
}

fn producer(
    source: &l::Source,
    text: &mut Intrinsics,
    decl: &l::Declaration,
    option: &Value,
    string: &Value,
) -> Result<()> {
    let f = frame(decl)?;
    if !nominals::closed_local(decl)
        || decl.src != "Normal"
        || f.arity != 1
        || f.locals.len() != 6
        || f.steps.len() != 11
        || f.ty(0) != option
        || f.ty(4) != string
    {
        return Err(SOURCE.into());
    }
    let (bound, view) = header(source, decl, text, f)?;
    let mut st = State::new(source, f, bound, view, Some(string));
    st.glue = Some(text.standard_destructor(source)?);
    parameters(&mut st)?;
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let switch = &f.step(5)["Switch"];
    let arms = &switch["branches"];
    let Some([empty, other]) = arms.as_array().map(Vec::as_slice) else {
        return Err(SOURCE.into());
    };
    let wrap = |tag: usize, fields: Value| json!({"Aggregate":[{"Adt":[option["Untagged"]["Adt"],tag,null]},fields]});
    if !f.live(0, 0)
        || !f.live(1, 2)
        || !f.live(2, 3)
        || f.ty(2) != &boolean
        || argument(&mut st, 3, 3, Kind::View)? != ValueId(0)
        || f.step(5)
            != &json!({"Switch":{"data":{"scrutinee":{"Value":{"Move":f.place(2)}},
            "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean}},1]],"fallback":0},"branches":arms}})
        || empty["statements"] != json!([])
        || !f.dead(6, 3)
        || !f.assign(7, 0, wrap(0, json!([])))
        || !f.dead(8, 2)
        || !f.dead(9, 1)
        || f.step(10) != "Return"
    {
        return Err(SOURCE.into());
    }
    let (callee, g) = f.call(4, 2, &[3])?;
    nominals::function(source, callee)?;
    unary(g, &st)?;
    let call: l::CallStatement =
        serde_json::from_value(f.step(4)["Call"].clone()).map_err(|_| SOURCE)?;
    if text.validate_str_method(&call, true)? != Some(Method::IsEmpty) {
        return Err(SOURCE.into());
    }
    let sf = Frame {
        steps: other["statements"].as_array().ok_or(SOURCE)?,
        ..f
    };
    st.frame = sf;
    if sf.steps.len() != 12
        || !sf.dead(0, 3)
        || !sf.live(1, 4)
        || !sf.live(2, 5)
        || argument(&mut st, 3, 5, Kind::View)? != ValueId(0)
        || !sf.dead(5, 5)
        || !sf.assign(6, 0, wrap(1, json!([{"Move":sf.place(4)}])))
        || !sf.dead(8, 4)
        || !sf.dead(9, 2)
        || !sf.dead(10, 1)
        || sf.step(11) != "Return"
    {
        return Err(SOURCE.into());
    }
    let (callee, g) = sf.call(4, 4, &[5])?;
    methods::format(
        source,
        callee,
        g,
        &st.view,
        string,
        st.region(&g["regions"][0])?,
    )?;
    if sf.step(7).as_object().is_none_or(|o| o.len() != 1) {
        return Err(CLEANUP.into());
    }
    st.release(&sf.step(7)["Drop"], 4, false)
}

struct Calls<'a> {
    state: State<'a>,
    raw: &'a Value,
    owner: usize,
    drops: optional_drops::Intrinsics,
    option: l::Adt,
}
impl Calls<'_> {
    fn closure(
        &self,
        step: usize,
        dest: usize,
        input: usize,
        env: usize,
        method: &str,
    ) -> Result<usize> {
        let state = &self.state;
        let f = state.frame;
        let site = &f.step(step)["Call"];
        let target = &site["call"]["func"]["Regular"];
        let callee = id(&target["kind"]["Fun"])?;
        let declared = nominals::function(state.source, callee)?;
        let unwind = &site["on_unwind"];
        if declared.item_meta.name.last().and_then(l::PathPart::ident) != Some(method)
            || f.step(step)
                != &json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":callee},"generics":target["generics"]}},
            "args":[{"Move":f.place(input)},{"Move":f.place(env)}],"safety":"Inherit"},"dest":f.place(dest),"on_unwind":unwind}})
        {
            return Err(CALL.into());
        }
        let steps = unwind["statements"].as_array().ok_or(CLEANUP)?;
        let Some((first, rest)) = steps.split_first() else {
            return Err(CLEANUP.into());
        };
        let drop = &first["kind"]["Drop"];
        if first["kind"]
            != json!({"Drop":{"place":f.place(input),"kind":"Conditional","fn_ptr":drop["fn_ptr"],"on_unwind":drop["on_unwind"]}})
        {
            return Err(CLEANUP.into());
        }
        self.drops
            .check_drop(&drop["fn_ptr"], &drop["kind"], &self.option, state.bound)?;
        state.unwind(&drop["on_unwind"], true)?;
        state.unwind(&json!({"statements":rest}), false)?;
        crate::llbc_specialization::check_text_option(
            self.raw,
            self.owner,
            site,
            state.string.ok_or(CALL)?,
            &state.view,
            state.bound.try_into().map_err(|_| CALL)?,
        )
    }

    fn environment(&self, step: usize, local: usize, fields: Value) -> Result<()> {
        let f = self.state.frame;
        let actual = &f.step(step)["Assign"][1]["Aggregate"][0]["Adt"][0];
        let slot = &f.ty(local)["Untagged"]["Adt"];
        let n = id(&slot["id"])?;
        let count = slot["generics"]["regions"].as_array().ok_or(CALL)?.len();
        for (adt, ty) in [
            (slot, f.ty(local)),
            (actual, &json!({"Untagged":{"Adt":actual}})),
        ] {
            let regions = adt["generics"]["regions"].as_array().ok_or(CALL)?;
            if regions.len() != count
                || *ty
                    != json!({"Untagged":{"Adt":{"id":n,"builtin":null,
                "generics":{"regions":regions,"types":[],"trait_refs":[],"const_generics":[]}}}})
            {
                return Err(CALL.into());
            }
            for r in regions {
                self.state.region(r)?;
            }
        }
        if !f.assign(
            step,
            local,
            json!({"Aggregate":[{"Adt":[actual,null,null]},fields]}),
        ) {
            return Err(CALL.into());
        }
        Ok(())
    }
}

pub(in crate::compilation::text_values) fn lower(
    source: &l::Source,
    decl: &l::Declaration,
    text: &mut Intrinsics,
    f: Frame<'_>,
    raw: &Value,
) -> Result<Function> {
    let (bound, view) = header(source, decl, text, f)?;
    let map = match (f.arity, f.locals.len(), f.steps.len()) {
        (1, 7, 19) => true,
        (2, 7, 17) => false,
        _ => return Err(CALL.into()),
    };
    let option_id = l::option_schema::identify(source)?.ok_or(SOURCE)?;
    let option = f.ty(3);
    let string = &option["Untagged"]["Adt"]["generics"]["types"][0];
    checked_string(source, text, string)?;
    if *option != adt(option_id, None, &[string])
        || (map && (f.ty(0) != string || f.ty(2) != option))
        || (!map && *f.ty(0) != json!({"Untagged":{"Scalar":"Bool"}}))
    {
        return Err(SOURCE.into());
    }
    let mut state = State::new(source, f, bound, view, Some(string));
    state.panic = l::generated_destruct::panic_in_cleanup(source)?;
    parameters(&mut state)?;
    let start = if map { 2 } else { 1 };
    if !f.live(0, 0)
        || (map && !f.live(1, 2))
        || !f.live(start, 3)
        || !f.live(start + 1, 4)
        || !f.dead(start + 4, 4)
        || !f.live(start + 5, 5)
    {
        return Err(CALL.into());
    }
    let input = argument(&mut state, start + 2, 4, Kind::View)?;
    let (callee, g) = f.call(start + 3, 3, &[4])?;
    unary(g, &state)?;
    producer(
        source,
        text,
        nominals::function(source, callee)?,
        option,
        string,
    )?;
    let capture = if map {
        None
    } else {
        Some(argument(&mut state, 8, 6, Kind::ViewLoan)?)
    };
    let calls = Calls {
        state,
        raw,
        owner: decl.def_id,
        drops: optional_drops::Intrinsics::identify(source, Some(option_id))?,
        option: serde_json::from_value(option["Untagged"]["Adt"].clone()).map_err(|_| SOURCE)?,
    };
    let (some, none, result) = if map {
        if !f.dead(10, 5)
            || !f.dead(11, 3)
            || !f.live(12, 6)
            || !f.dead(15, 6)
            || !f.dead(16, 2)
            || !f.dead(17, 1)
            || f.step(18) != "Return"
        {
            return Err(CALL.into());
        }
        calls.environment(8, 5, json!([]))?;
        calls.environment(13, 6, json!([]))?;
        (
            calls.closure(9, 2, 3, 5, "map")?,
            Some(calls.closure(14, 0, 2, 6, "unwrap_or_else")?),
            Type::String,
        )
    } else {
        if !f.live(7, 6)
            || !f.dead(10, 6)
            || !f.dead(12, 5)
            || !f.dead(13, 3)
            || !f.dead(14, 2)
            || !f.dead(15, 1)
            || f.step(16) != "Return"
        {
            return Err(CALL.into());
        }
        calls.environment(9, 5, json!([{"Move":f.place(6)}]))?;
        (calls.closure(11, 0, 3, 5, "is_some_and")?, None, Type::Bool)
    };

    // Keep both closures lazy. Nothing on the None path reads the moved
    // String. The Some edge carries the original text and immutable capture.
    let flag = ValueId(f.arity);
    let mut arguments = vec![input];
    arguments.extend(capture);
    let entry = Block {
        parameters: (0..f.arity).map(|i| (ValueId(i), Type::Str)).collect(),
        instructions: vec![Instruction {
            result: flag,
            operation: Operation::StrIsEmpty(input),
        }],
        terminator: Terminator::Branch {
            condition: flag,
            yes: Edge {
                target: BlockId(2),
                arguments: vec![],
            },
            no: Edge {
                target: BlockId(1),
                arguments,
            },
        },
    };
    let present = body::lower(&calls, text, some, flag.0 + 1, true, capture.is_some())?;
    let next = flag.0 + 1 + present.parameters.len() + present.instructions.len();
    let absent = if let Some(id) = none {
        body::lower(&calls, text, id, next, false, false)?
    } else {
        Block {
            parameters: vec![],
            instructions: vec![Instruction {
                result: ValueId(next),
                operation: Operation::Literal(core_ir::Value::Bool(false)),
            }],
            terminator: Terminator::Return(ValueId(next)),
        }
    };
    Ok(Function {
        parameters: vec![Type::Str; f.arity],
        result,
        blocks: vec![entry, present, absent],
    })
}
