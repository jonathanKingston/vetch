//! A deliberately linear, single-use subset. Discover transfers only from
//! checked statements. The recursive scan is a refusal check for extra uses,
//! including hidden projections and unwind paths, never a source of targets.
use super::{BTreeSet, Context, Frame, Id, Result, Transfer, Value, copy, json, types};

pub(super) fn mentions(value: &Value, pointers: &BTreeSet<Id>, cleanup: Option<Id>) -> bool {
    match value {
        Value::Object(fields) => fields.iter().any(|(key, child)| match key.as_str() {
            "FnPtr" | "FnDef" => true,
            "Cast" if child == "FnDefToFnPtr" => true,
            "Local" | "StorageLive" | "StorageDead" => types::id(child).is_ok_and(|id| {
                pointers.contains(&id) && !(key == "StorageDead" && cleanup == Some(id))
            }),
            _ => mentions(child, pointers, cleanup),
        }),
        Value::Array(values) => values.iter().any(|v| mentions(v, pointers, cleanup)),
        _ => false,
    }
}

fn is_pointer(ty: &Value) -> bool {
    ty["Untagged"].get("FnPtr").is_some()
}

impl Frame<'_> {
    pub(super) fn transfers(&self, cx: &Context<'_>, input: Option<Id>) -> Result<Vec<Transfer>> {
        let mut pointers = BTreeSet::new();
        for (id, local) in self.locals.iter().enumerate() {
            let ty = &local["ty"];
            if is_pointer(ty) {
                if id <= self.inputs.len() && Some(id) != input
                    || local.get("drop_flag_for") != Some(&Value::Null)
                    || local["borrowck_constraints"] != json!([])
                {
                    return Err("unexpected callback local or parameter".into());
                }
                pointers.insert(id);
            } else if mentions(ty, &BTreeSet::new(), None) {
                return Err("nested callback storage is unsupported".into());
            }
        }
        let mut remaining = pointers.clone();
        let mut edges = Vec::new();
        let mut pos = 0;
        let invalid = "callback pointer escapes its single-use scope";
        while pos < self.statements.len() {
            let kind = &self.statements[pos]["kind"];
            if let Some(temp) = kind.get("StorageLive").and_then(|n| types::id(n).ok())
                && pointers.contains(&temp)
            {
                if input == Some(temp)
                    || !remaining.remove(&temp)
                    || *kind != json!({"StorageLive":temp})
                    || self
                        .statements
                        .get(pos + 3)
                        .is_none_or(|s| s["kind"] != json!({"StorageDead":temp}))
                {
                    return Err(invalid.into());
                }
                edges.push(self.transfer(cx, pos + 1, temp, input, &pointers)?);
                pos += 4;
                continue;
            }
            if let Some(formal) = input
                && *kind == json!({"StorageDead":formal})
            {
                if edges.is_empty() || !remaining.remove(&formal) {
                    return Err(invalid.into());
                }
            } else if kind == "Return" {
                if pos + 1 != self.statements.len() {
                    return Err("unreachable callback statements".into());
                }
            } else {
                // Ordinary statements and their effects remain for body lowering.
                // Only cleanup may also close an incoming pointer.
                if ![
                    "StorageLive",
                    "StorageDead",
                    "Assign",
                    "Call",
                    "Borrowck",
                    "Drop",
                ]
                .iter()
                .any(|tag| kind.get(tag).is_some())
                    || mentions(kind, &pointers, input)
                {
                    return Err(invalid.into());
                }
                if let Some(call) = kind.get("Call") {
                    let callee =
                        cx.function(types::id(&call["call"]["func"]["Regular"]["kind"]["Fun"])?)?;
                    if mentions(&callee.signature, &BTreeSet::new(), None) {
                        return Err("unwitnessed call with callback parameter".into());
                    }
                }
            }
            pos += 1;
        }
        if !remaining.is_empty() || self.statements.last().is_none_or(|s| s["kind"] != "Return") {
            return Err(invalid.into());
        }
        Ok(edges)
    }

    fn transfer(
        &self,
        cx: &Context<'_>,
        pos: usize,
        temp: Id,
        input: Option<Id>,
        pointers: &BTreeSet<Id>,
    ) -> Result<Transfer> {
        let ty = self.ty(temp)?;
        let place = json!({"kind":{"Local":temp},"ty":ty});
        let assign = &self.statements[pos]["kind"]["Assign"];
        if assign.as_array().is_none_or(|a| a.len() != 2) || assign[0] != place {
            return Err("callback assignment has the wrong local or type".into());
        }
        if let Some(formal) = input
            && (self.ty(formal)? != ty
                || assign[1] != copy::checked_use(cx.source, formal, ty, &assign[1], self.bound)?)
        {
            return Err("callback helper must copy its exact input".into());
        }
        let statement = &self.statements[pos + 1]["kind"]["Call"];
        let call = &statement["call"];
        let reference = &call["func"]["Regular"];
        let callee = cx.function(types::id(&reference["kind"]["Fun"])?)?;
        let bad = "callback call disagrees with its callee";
        let regions = reference["generics"]["regions"].as_array().ok_or(bad)?;
        let args = call["args"].as_array().ok_or(bad)?;
        let inputs = callee.signature["inputs"].as_array().ok_or(bad)?;
        let destination = types::id(&statement["dest"]["kind"]["Local"])?;
        let output = self.ty(destination)?;
        if statement.as_object().is_none_or(|o| o.len() != 3)
            || call.as_object().is_none_or(|o| o.len() != 3)
            || call["safety"] != "Inherit"
            || call["func"]
                != json!({"Regular":{"kind":{"Fun":callee.def_id},"generics":types::arguments(regions)}})
            || regions.iter().any(|r| !types::body_region(r, self.bound))
            || args.len() != inputs.len()
            || *output != callee.signature["output"]
            || pointers.contains(&destination)
            || statement["dest"] != json!({"kind":{"Local":destination},"ty":output})
        {
            return Err(bad.into());
        }
        let mut argument = None;
        let mut region = 0;
        let mut moved = BTreeSet::new();
        for (i, (arg, expected)) in args.iter().zip(inputs).enumerate() {
            let local = types::id(&arg["Move"]["kind"]["Local"])?;
            let actual = self.ty(local)?;
            if !moved.insert(local)
                || *arg != json!({"Move":{"kind":{"Local":local},"ty":actual}})
                || !types::matches_input(expected, actual, region, self.bound)
            {
                return Err(bad.into());
            }
            if is_pointer(expected) && (local != temp || argument.replace(i).is_some()) {
                return Err(bad.into());
            }
            region += usize::from(expected["Untagged"].get("Ref").is_some());
        }
        if region != regions.len() {
            return Err(bad.into());
        }
        self.unwind(cx, &statement["on_unwind"], pointers, input)?;
        Ok(Transfer {
            caller: self.decl.def_id,
            assignment: pos,
            input,
            temporary: temp,
            callee: callee.def_id,
            argument: argument.ok_or(bad)?,
            destination,
        })
    }

    // Preserve the resume edge. A conditional state drop belongs to the
    // caller's cleanup proof, never to a pointer erasure rule.
    fn unwind(
        &self,
        cx: &Context<'_>,
        block: &Value,
        pointers: &BTreeSet<Id>,
        input: Option<Id>,
    ) -> Result<()> {
        let bad = "unexpected callback call cleanup";
        let (last, rest) = block["statements"]
            .as_array()
            .and_then(|s| s.split_last())
            .ok_or(bad)?;
        if last["kind"] != "UnwindResume" || mentions(block, pointers, input) {
            return Err(bad.into());
        }
        if input.is_some() {
            if rest.len() != self.inputs.len()
                || rest
                    .iter()
                    .zip((1..=rest.len()).rev())
                    .any(|(s, id)| s["kind"] != json!({"StorageDead":id}))
            {
                return Err(bad.into());
            }
        } else {
            // If the constructor stores the state in a local, require its
            // conditional cleanup on every registration, even the direct one.
            let state = self.ty(0)?;
            let mut owners = self
                .locals
                .iter()
                .enumerate()
                .skip(1)
                .filter(|(_, entry)| entry["ty"] == *state);
            let Some((owner, _)) = owners.next() else {
                return if rest.is_empty() {
                    Ok(())
                } else {
                    Err(bad.into())
                };
            };
            let [statement] = rest else {
                return Err(bad.into());
            };
            let drop = &statement["kind"]["Drop"];
            let cleanup = drop["on_unwind"]["statements"].as_array().ok_or(bad)?;
            let mut candidates =
                cx.source
                    .translated
                    .trait_impls
                    .iter()
                    .flatten()
                    .filter(|entry| {
                        entry["src"] == "Builtin"
                            && entry["impl_trait"]["generics"]["types"] == json!([state])
                    });
            let (Some(entry), None) = (candidates.next(), candidates.next()) else {
                return Err(bad.into());
            };
            let glue = super::l::generated_destruct::check(cx.source, entry)?;
            let panic = super::l::generated_destruct::panic_in_cleanup(cx.source)?.ok_or(bad)?;
            let region = &drop["fn_ptr"]["generics"]["regions"][0];
            if !types::body_region(region, self.bound)
                || drop["fn_ptr"]
                    != json!({"kind":{"Fun":glue},"generics":types::arguments(std::slice::from_ref(region))})
                || drop["kind"] != "Conditional"
                || owners.next().is_some()
                || drop["place"] != json!({"kind":{"Local":owner},"ty":state})
                || cleanup.len() != 1
                || cleanup[0]["kind"]
                    != json!({"UnwindTerminate":["InCleanup",{"id":panic,"generics":types::arguments(&[])}]})
            {
                return Err(bad.into());
            }
        }
        Ok(())
    }
}
