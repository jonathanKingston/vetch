//! Check every occurrence of the original reference-valued temporaries,
//! including the two-phase borrow, Option tags and item projections.
use super::*;

fn live(n: usize) -> Value {
    json!({"kind":{"StorageLive":n}})
}
fn dead(n: usize) -> Value {
    json!({"StorageDead":n})
}
fn moved(p: &Value) -> Value {
    json!({"Move":p})
}
fn project(base: &Value, kind: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[base,kind]},"ty":ty})
}

pub(in crate::scalar_core) fn match_next(branch: &Value, option: &Value) -> Option<()> {
    let s = &branch["kind"]["Switch"];
    let data = &s["data"];
    let tagged = &option["ty"]["Untagged"]["Adt"];
    let tag = |n: usize| json!([{"Untagged":{"kind":{"Discriminant":[tagged,n]},"ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}},n]);
    let [absent, present] = s["branches"].as_array()?.as_slice() else {
        return None;
    };
    let [exit] = absent["statements"].as_array()?.as_slice() else {
        return None;
    };
    (*data
        == json!({"scrutinee":{"Discriminant":option},"branches":[tag(0),tag(1)],"fallback":null})
        && exit["kind"] == json!({"Break":0})
        && present["statements"] == json!([]))
    .then_some(())
}

impl Context<'_> {
    fn copy_source<'a>(&self, stmt: &'a Value) -> Option<&'a Value> {
        let operands = stmt["kind"]["Assign"][1]["Use"].as_array()?;
        let [op, mode] = operands.as_slice() else {
            return None;
        };
        let [source, proof] = op["Copy"].as_array()?.as_slice() else {
            return None;
        };
        self.copy_witness(&source["ty"], proof)?;
        (mode == "Yes").then_some(source)
    }

    fn call<'a>(&self, row: &'a Value, input: &Value) -> Option<&'a Value> {
        let raw = &row["kind"]["Call"];
        let typed: l::CallStatement = serde_json::from_value(raw.clone()).ok()?;
        let target = &raw["call"]["func"]["Regular"];
        if ranges::evidence::function(self.t, target, "core::array::impl::as_slice", None).is_some()
        {
            let [abort] = raw["on_unwind"]["statements"].as_array()?.as_slice() else {
                return None;
            };
            if abort["kind"] != "UndefinedBehavior" {
                return None;
            }
        } else {
            cleanup_free_call(&typed).ok()?;
        }
        (raw["call"]["args"] == json!([moved(input)])
            && raw["call"]["safety"] == "Inherit"
            && typed.on_unwind.statements.iter().all(
                |s| !matches!(s.kind,l::StatementKind::StorageDead(n) if n>=self.locals.len()),
            )
            && id(&target["kind"]["Fun"]).is_some())
        .then_some(target)
    }

    fn loan<'a>(
        &mut self,
        row: &'a Value,
        base: &Value,
        shape: &Value,
        kind: &str,
    ) -> Option<&'a Value> {
        let raw = &row["kind"]["Assign"];
        let place = &raw[0];
        let access = if kind == "Shared" { "Shared" } else { "Mut" };
        self.take(place, &borrow(&region(), shape, access), 2)?;
        let unit = json!({"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":{"Untagged":{"Adt":{
            "id":0,"builtin":"Tuple","generics":arguments(&[],&[])}}}}}});
        let loan = &raw[1]["Ref"];
        (loan["ptr_metadata"] == unit
            && loan["kind"] == kind
            && self.normalized(&loan["place"])? == self.normalized(base)?)
        .then_some(place)
    }
    fn owner(&self) -> Value {
        let ty = if self.input {
            borrow(&region(), &slice(&word()), "Shared")
        } else {
            array(&word(), &int("Usize", self.elements.len()))
        };
        place(self.elements[0], &ty)
    }
    fn array_loan<'a>(&mut self, row: &'a Value) -> Option<&'a Value> {
        let base = self.owner();
        self.loan(row, &base, &base["ty"], "Shared")
    }

    pub(super) fn specialize(&mut self, rows: &mut Vec<Value>, i: usize) -> Option<usize> {
        let [first, second, view, retire, method] = &rows[i.checked_sub(4)?..=i] else {
            return None;
        };
        let temp = self.array_loan(first)?;
        let ty = &self.owner()["ty"];
        let inner = project(temp, json!("Deref"), ty);
        let reference = self.loan(second, &inner, ty, "Shared")?;
        self.inherent(self.call(view, reference)?, true)?;
        let argument = &view["kind"]["Call"]["dest"];
        self.take(argument, &borrow(&region(), &slice(&word()), "Shared"), 2)?;
        let target = self.call(method, argument)?;
        let callee = id(&target["kind"]["Fun"])?;
        let f = self.t.fun_decls.get(callee)?.as_ref()?;
        let mut expected = arguments(&[], &[]);
        expected["regions"] = json!([region()]);
        if f.def_id != callee
            || !evidence::private_slice(f)
            || retire["kind"] != dead(local(reference)?)
            || self.normalized(&target["generics"])? != expected
            || method["kind"]["Call"]["dest"]["ty"] != word()
        {
            return None;
        }
        let call = &mut rows[i]["kind"]["Call"]["call"];
        call["func"]["Regular"]["generics"] = arguments(&[], &[]);
        call["args"] = Value::Array(
            self.elements
                .iter()
                .map(|&n| copied(&place(n, &word())))
                .collect(),
        );
        rows.drain(i - 4..i);
        Some(callee)
    }

    fn setup(&mut self, prefix: &[Value], next: &Value) -> Option<(usize, usize, bool)> {
        let [chain @ .., into, retire, live_state, setup] = prefix else {
            return None;
        };
        let it = iter(self.iter, &region(), &word());
        let initialized = &into["kind"]["Call"]["dest"];
        let state = &setup["kind"]["Assign"][0];
        let adapter = ranges::evidence::adapter_type(self.t, &initialized["ty"], "enumerate");
        let shape = adapter.map_or_else(|| it.clone(), |n| nominal(n, &it));
        self.take(initialized, &shape, 2)?;
        let cursor = self.take(state, &shape, 2)?;
        if live_state["kind"] != live(cursor)["kind"]
            || setup["kind"] != use_value(state, &moved(initialized))["kind"]
        {
            return None;
        }
        let (begin, argument) = if let Some(adapter) = adapter {
            if self.input {
                return None;
            }
            let [
                before @ ..,
                loan,
                view,
                end_loan,
                iter_call,
                end_view,
                enumerate,
                end_iterator,
            ] = chain
            else {
                return None;
            };
            let reference = self.array_loan(loan)?;
            let slice_place = &view["kind"]["Call"]["dest"];
            let iter_place = &iter_call["kind"]["Call"]["dest"];
            let enumerated = &enumerate["kind"]["Call"]["dest"];
            self.take(
                slice_place,
                &borrow(&region(), &slice(&word()), "Shared"),
                2,
            )?;
            self.take(iter_place, &it, 2)?;
            self.take(enumerated, &shape, 2)?;
            self.inherent(self.call(view, reference)?, true)?;
            self.inherent(self.call(iter_call, slice_place)?, false)?;
            self.enumeration(
                adapter,
                self.call(enumerate, iter_place)?,
                self.call(into, enumerated)?,
                next,
            )?;
            if end_loan["kind"] != dead(local(reference)?)
                || end_view["kind"] != dead(local(slice_place)?)
                || end_iterator["kind"] != dead(local(iter_place)?)
            {
                return None;
            }
            (before.len(), enumerated)
        } else {
            let (source, before) = chain.split_last()?;
            let input = if self.input {
                let input = &source["kind"]["Assign"][0];
                if self.normalized(self.copy_source(source)?)? != self.owner() {
                    return None;
                }
                self.take(input, &borrow(&region(), &slice(&word()), "Shared"), 2)?;
                input
            } else {
                self.array_loan(source)?
            };
            self.direct(self.call(into, input)?, false)?;
            self.direct(next, true)?;
            (before.len(), input)
        };
        (retire["kind"] == dead(local(argument)?)).then_some((begin, cursor, adapter.is_some()))
    }

    pub(super) fn iteration(&mut self, rows: &mut Vec<Value>) -> Option<()> {
        let i = rows.iter().position(|s| s["kind"].get("Loop").is_some())?;
        let loop_rows = rows[i]["kind"]["Loop"]["statements"].as_array()?;
        let [
            live_option,
            live_loan,
            live_reserve,
            first,
            second,
            advance,
            end_loan,
            branch,
            rest @ ..,
        ] = loop_rows.as_slice()
        else {
            return None;
        };
        let state = &rows.get(i.checked_sub(1)?)?["kind"]["Assign"][0];
        let shape = self.normalized(&state["ty"])?;
        let reserved = self.loan(first, state, &shape, "Mut")?;
        let reborrow = self.loan(
            second,
            &project(reserved, json!("Deref"), &shape),
            &shape,
            "TwoPhaseMut",
        )?;
        let next = self.call(advance, reborrow)?;
        let (begin, cursor, numbered) = self.setup(&rows[..i], next)?;
        let reference = borrow(&region(), &word(), "Shared");
        let payload = if numbered {
            enumerated(&reference)
        } else {
            reference.clone()
        };
        let option = &advance["kind"]["Call"]["dest"];
        let result = self.take(
            option,
            &nominal(self.option, &payload),
            if numbered { 4 } else { 3 },
        )?;
        if live_option["kind"] != live(result)["kind"]
            || live_loan["kind"] != live(local(reborrow)?)["kind"]
            || live_reserve["kind"] != live(local(reserved)?)["kind"]
            || end_loan["kind"] != dead(local(reborrow)?)
        {
            return None;
        }
        match_next(branch, option)?;
        let some = project(option, json!({"Field":[1,0]}), &payload);
        let (index, rest) = if numbered {
            let [start, binding, tail @ ..] = rest else {
                return None;
            };
            let dest = &binding["kind"]["Assign"][0];
            let n = self.checked(dest, &usize_type())?;
            let projected = project(&some, json!({"Field":[null,0]}), &usize_type());
            if n <= self.args
                || start["kind"] != live(n)["kind"]
                || self.normalized(self.copy_source(binding)?)? != self.normalized(&projected)?
            {
                return None;
            }
            (Some(n), tail)
        } else {
            (None, rest)
        };
        let [start, binding, tail @ ..] = rest else {
            return None;
        };
        let dest = &binding["kind"]["Assign"][0];
        let item = self.take(dest, &reference, 2)?;
        let item_field = if numbered {
            project(&some, json!({"Field":[null,1]}), &reference)
        } else {
            some
        };
        if start["kind"] != live(item)["kind"]
            || self.normalized(self.copy_source(binding)?)? != self.normalized(&item_field)?
        {
            return None;
        }
        let mut tail = tail.to_vec();
        let read = project(dest, json!("Deref"), &word());
        let statement = tail
            .iter_mut()
            .find(|s| self.copy_source(s) == Some(&read))?;
        let target = &statement["kind"]["Assign"][0];
        self.checked(target, &word())?;
        *statement = use_value(target, &copied(&place(item, &word())));
        let limit = self.elements.len();
        self.condition = Some(result);
        let mut body = counted(&self.elements, cursor, result, item, index);
        body.append(&mut tail);
        rows.splice(
            begin..=i,
            [
                live(cursor),
                use_value(&place(cursor, &word()), &json!({"Const":int("U32",0)})),
                json!({"kind":{"Loop":{"statements":body}}}),
            ],
        );
        if self.input {
            for s in rows {
                visit_locals(s, self.locals, Some(limit - 1))?;
            }
        }
        Some(())
    }
}

// Test the bound before selecting a scalar slot. Increment the cursor before
// the user body, matching Iterator::next even for continue and early return.
fn counted(
    elements: &[usize],
    cursor: usize,
    condition: usize,
    item: usize,
    index: Option<usize>,
) -> Vec<Value> {
    let current = place(cursor, &word());
    let active = place(condition, &json!({"Untagged":{"Scalar":"Bool"}}));
    let flag = json!({"Untagged":{"kind":{"Bool":false},"ty":active["ty"]}});
    let mut header = vec![
        live(condition),
        assign(
            &active,
            &json!({"BinaryOp":["Lt",copied(&current),{"Const":int("U32",elements.len())}]}),
        ),
        json!({"kind":{"Switch":{"data":{"scrutinee":{"Value":moved(&active)},"branches":[[flag,0]],"fallback":1},
            "branches":[{"statements":[{"kind":{"Break":0}}]},{"statements":[]}]}}}),
    ];
    if let Some(n) = index {
        header.push(live(n));
        header.push(assign(
            &place(n, &usize_type()),
            &json!({"UnaryOp":[{"Cast":usize_type()["Untagged"]},copied(&current)]}),
        ));
    }
    header.push(live(item));
    let choices: Vec<_> = elements
        .iter()
        .map(|&n| use_value(&place(item, &word()), &copied(&place(n, &word()))))
        .collect();
    if choices.len() == 1 {
        header.push(choices[0].clone());
    } else {
        let last = choices.len() - 1;
        let labels: Vec<_> = (0..last).map(|i| json!([int("U32", i), i])).collect();
        let arms: Vec<_> = choices
            .into_iter()
            .map(|choice| json!({"statements":[choice]}))
            .collect();
        header.push(json!({"kind":{"Switch":{"data":{"scrutinee":{"Value":copied(&current)},"branches":labels,"fallback":last},"branches":arms}}}));
    }
    header.push(assign(
        &current,
        &json!({"BinaryOp":[{"Add":"Panic"},copied(&current),{"Const":int("U32",1)}]}),
    ));
    header
}
