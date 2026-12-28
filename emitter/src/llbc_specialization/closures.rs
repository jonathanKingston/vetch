//! Closure conversion for a closed scalar unit. No function values cross
//! the boundary. The environment and tuple are flattened, in source order,
//! into scalar temporaries and ordinary private call parameters. Shared
//! references are read once and their origins must remain immutable.
mod evidence;
mod helpers;
mod mutable;
mod option;
pub(crate) use option::check_text_option;
mod rewrite;
use super::*;
use evidence::Closure;

const MAX_FIELDS: usize = 32;

fn scalar(ty: &Value) -> bool {
    ty["Untagged"].get("Scalar").is_some()
}

fn shared(ty: &Value) -> Option<&Value> {
    let parts = ty["Untagged"]["Ref"].as_array()?;
    (parts.len() == 3 && parts[2] == "Shared").then(|| &parts[1])
}

fn region(value: &Value, bound: usize) -> bool {
    keys(value, &["Body"]) && index(&value["Body"]).is_ok_and(|n| n < bound)
}

fn regions(g: &Value, n: usize, bound: usize) -> bool {
    keys(g, &["regions", "types", "const_generics", "trait_refs"])
        && ["types", "const_generics", "trait_refs"]
            .iter()
            .all(|k| g[*k] == json!([]))
        && g["regions"]
            .as_array()
            .is_some_and(|r| r.len() == n && r.iter().all(|x| region(x, bound)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Scalar,
    Shared,
    Tuple,
    State(usize),
    Borrow(usize),
}

struct Slot {
    ty: Value,
    shape: Shape,
    parts: Vec<Value>,
}

struct Frame<'a> {
    t: &'a Value,
    locals: Vec<Value>,
    closures: &'a BTreeMap<usize, Closure>,
    helpers: &'a BTreeMap<usize, usize>,
    slots: Vec<Slot>,
    bound: usize,
    method: Option<usize>,
    // A copied environment owns fresh temporaries. Reassigning the source
    // after a move capture is legal, but not while a shared capture is live.
    frozen: BTreeSet<usize>,
    defined: BTreeSet<usize>,
}

fn layout(
    t: &Value,
    ty: &Value,
    states: &BTreeMap<usize, Closure>,
    bound: usize,
    method: Option<usize>,
) -> Result<(Shape, Vec<Value>)> {
    let reference = shared(ty);
    if reference.is_some() && !region(&ty["Untagged"]["Ref"][0], bound) {
        return Err("closure reference outside its body".into());
    }
    let inner = reference.unwrap_or(ty);
    if scalar(inner) || (reference.is_none() && option::payload(t, inner).is_some()) {
        return Ok((
            if reference.is_some() {
                Shape::Shared
            } else {
                Shape::Scalar
            },
            vec![inner.clone()],
        ));
    }
    let adt = &inner["Untagged"]["Adt"];
    if reference.is_none() && adt["builtin"] == "Tuple" {
        let fields = evidence::tuple(t, inner, method.is_some_and(|id| states[&id].by_ref))?;
        return Ok((
            Shape::Tuple,
            fields
                .iter()
                .map(|ty| shared(ty).unwrap_or(ty).clone())
                .collect(),
        ));
    }
    let id = index(&adt["id"]).map_err(|_| "unsupported closure local type")?;
    let state = states.get(&id).ok_or("unsupported closure environment")?;
    if !keys(adt, &["id", "builtin", "generics"])
        || !adt["builtin"].is_null()
        || (method != Some(id) && !regions(&adt["generics"], state.lifetimes, bound))
    {
        return Err("invalid closure environment arguments".into());
    }
    let fields = state
        .fields
        .iter()
        .map(|f| shared(f).unwrap_or(f).clone())
        .collect();
    Ok((
        if reference.is_some() {
            Shape::Borrow(id)
        } else {
            Shape::State(id)
        },
        fields,
    ))
}

fn convert(
    t: &Value,
    id: usize,
    states: &BTreeMap<usize, Closure>,
    helpers: &BTreeMap<usize, usize>,
    method: Option<usize>,
) -> Result<Value> {
    let mut decl = t["fun_decls"][id].clone();
    checked_item(&decl)?;
    if generic(&decl)
        || (method.is_none()
            && (decl["src"] != "Normal"
                || decl["signature"]["abi"] != "Rust"
                || !array(&decl["generics"]["regions"])?.is_empty()))
    {
        return Err("closures require local monomorphic callers".into());
    }
    let _: llbc::Body = serde_json::from_value(decl["body"].clone())
        .map_err(|e| format!("invalid closure body: {e}"))?;
    let signature = &decl["signature"];
    let body = &decl["body"]["Structured"];
    let bound = index(&body["bound_body_regions"])?;
    let inputs = array(&signature["inputs"])?;
    let old = array(&body["locals"]["locals"])?;
    if old.len() <= inputs.len()
        || body["locals"]["arg_count"] != inputs.len()
        || !(scalar(&signature["output"])
            || (method.is_some() && option::payload(t, &signature["output"]).is_some()))
        || signature["output"] != old[0]["ty"]
        || signature["is_unsafe"] != false
        || signature["is_variadic"] != false
    {
        return Err("invalid closure caller signature".into());
    }
    let mut locals = vec![];
    let mut slots = vec![];
    let mut params = vec![];
    for (i, l) in old.iter().enumerate() {
        let ty = &l["ty"];
        let (shape, parts) = layout(t, ty, states, bound, method)?;
        if l["index"] != i || !l["drop_flag_for"].is_null() || (i == 0 && shape != Shape::Scalar) {
            return Err("invalid closure local identity".into());
        }
        if i > 0 && i <= inputs.len() {
            let matches = if method.is_some() && i == 1 && shared(ty).is_some() {
                shared(ty) == shared(&inputs[0])
            } else {
                ty == &inputs[i - 1]
            };
            let env = i == 1
                && helpers
                    .get(&id)
                    .is_some_and(|state| shape == Shape::State(*state));
            if !matches || (method.is_none() && !env && shape != Shape::Scalar) {
                return Err("invalid closure entry parameter".into());
            }
            params.extend(parts.iter().cloned());
        }
        let mut places = vec![];
        for part in parts {
            let next = locals.len();
            let mut local = l.clone();
            local["index"] = json!(next);
            local["ty"] = part.clone();
            if shape != Shape::Scalar {
                local["name"] = Value::Null;
            }
            locals.push(local);
            places.push(json!({"kind":{"Local":next},"ty":part}));
        }
        slots.push(Slot {
            shape,
            ty: ty.clone(),
            parts: places,
        });
    }
    let mut frame = Frame {
        t,
        locals,
        closures: states,
        helpers,
        slots,
        bound,
        method,
        frozen: BTreeSet::new(),
        defined: (1..=inputs.len()).collect(),
    };
    if let Some(state) = method {
        let expected = if states[&state].borrowed {
            Shape::Borrow(state)
        } else {
            Shape::State(state)
        };
        if frame.slots[1].shape != expected || frame.slots[2].shape != Shape::Tuple {
            return Err("invalid closure method formals".into());
        }
        decl["item_meta"]["name"] = json!([{"Ident":[format!("$closure_{id}"),0]}]);
        decl["src"] = json!("Normal");
        decl["signature"]["abi"] = json!("Rust");
        decl["generics"]["regions"] = json!([]);
        decl["generics"]["outlives"] = json!([]);
    }
    decl["signature"]["inputs"] = json!(params);
    let body = &mut decl["body"]["Structured"];
    frame.block(&mut body["body"], false)?;
    body["locals"] = json!({"arg_count":params.len(),"locals":frame.locals});
    Ok(decl)
}

pub(super) fn lower(t: &mut Value, owners: &BTreeSet<usize>) -> Result<()> {
    let mut states = BTreeMap::new();
    let mut writable = BTreeMap::new();
    for &owner in owners {
        let d = &t["fun_decls"][owner];
        for local in array(&d["body"]["Structured"]["locals"]["locals"])? {
            let Ok(id) = index(&local["ty"]["Untagged"]["Adt"]["id"]) else {
                continue;
            };
            if t["type_decls"][id]["src"].get("Closure").is_some() {
                let closure = evidence::check(t, id, d)?;
                if closure.mutable && writable.insert(owner, id).is_some() {
                    return Err("multiple mutable closure environments".into());
                }
                states.insert(id, closure);
            }
        }
    }
    let helpers = helpers::specialize(t, owners, &states)?;
    let mut methods = BTreeSet::new();
    for (&state, closure) in &states {
        let id = closure.method;
        if !methods.insert(id) || owners.contains(&id) {
            return Err("ambiguous closure method".into());
        }
        if !closure.mutable {
            t["fun_decls"][id] = convert(t, id, &states, &helpers, Some(state))?;
        }
    }
    for &id in owners {
        t["fun_decls"][id] = match writable.get(&id) {
            Some(&state) => mutable::lower(t, id, state, &states[&state], &helpers)?,
            None => convert(t, id, &states, &helpers, None)?,
        };
    }
    for (&id, &state) in &helpers {
        t["fun_decls"][id] = if states[&state].mutable {
            Value::Null
        } else {
            convert(t, id, &states, &helpers, None)?
        };
    }
    Ok(())
}
