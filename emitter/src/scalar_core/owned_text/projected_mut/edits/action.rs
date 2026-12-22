//! A closed dispatch on a checked fieldless enum. Both the outer code and
//! optional setter value require the original pure identity conversions.
//! Branch numbers, tags, fields, loans and targets all come from LLBC.
use super::*;
use crate::scalar_core::{dispatch_prefix, readonly_host_leaf};

const FLOW: &str = "text dispatch requires exact selector, argument, write and cleanup order";
const UNWIND: [usize; 4] = [4, 3, 2, 1];

pub(crate) struct Dispatch {
    pub selector: l::Id,
    pub model: l::Id,
    pub arms: Vec<(u32, Arm)>,
}

pub(crate) enum Arm {
    Append {
        callee: l::Id,
        plan: schedule::Schedule,
        row: l::Id,
    },
    ById(l::Id),
    Set {
        callee: l::Id,
        field: usize,
        nominal: l::Id,
        tags: Vec<u32>,
    },
}

fn require(ok: bool) -> Result<()> {
    if ok { Ok(()) } else { Err(FLOW.into()) }
}

fn store(row: &Value, dest: &Value, value: &Value) -> Result<()> {
    require(row["kind"] == json!({"Assign":[dest,{"Use":[value,"Yes"]}]}))
}

fn reject(row: &Value) -> Result<()> {
    store(
        row,
        &local_place(0, &boolean()),
        &json!({"Const":bool_constant(false)}),
    )
}

fn word_ty() -> Value {
    tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}))
}

fn target(row: &Value) -> Result<l::Id> {
    Ok(host_window::target(&typed_call(row)?))
}

struct Context<'a, 's> {
    scope: Scope<'a>,
    source: &'a l::Source,
    records: &'a RecordContext<'s>,
    model: &'a Value,
    text: &'a Value,
    copy: Value,
    live: BTreeSet<l::Id>,
}

impl Context<'_, '_> {
    fn local(&self, i: usize) -> Result<Value> {
        Ok(local_place(i, local_type(self.scope.slots, i)?))
    }
    fn start(&mut self, row: &Value) -> Result<Value> {
        let i = row["kind"]["StorageLive"].as_u64().ok_or(FLOW)? as usize;
        require(i > 4 && self.live.insert(i))?;
        marker(row, "StorageLive", i)?;
        self.local(i)
    }
    fn end(&self, row: &Value, slot: &Value) -> Result<()> {
        marker(row, "StorageDead", check_local(self.scope.slots, slot)?)
    }
    fn copy_word(&self, row: &Value, slot: &Value, arg: usize) -> Result<()> {
        require(slot["ty"] == word_ty())?;
        store(row, slot, &json!({"Copy":[self.local(arg)?,self.copy]}))
    }
    fn loan(&self, row: &Value, slot: &Value) -> Result<()> {
        let (dest, place, metadata) = borrow(row, "TwoPhaseMut")?;
        require(
            dest == slot
                && reference(&slot["ty"], "Mut", self.scope.bound)? == self.model
                && *place == dereference(1, local_type(self.scope.slots, 1)?, self.model)
                && *metadata == thin(self.scope.unit),
        )
    }
    fn convert(&mut self, rows: &[Value], arg: usize) -> Result<(Value, l::Id)> {
        let [live, temp, read, invoke, dead] = rows else {
            return Err(FLOW.into());
        };
        let result = self.start(live)?;
        let value = self.start(temp)?;
        self.copy_word(read, &value, arg)?;
        let id = target(invoke)?;
        require(
            *self
                .scope
                .call(invoke, id, 0, &[moved(&value)], &result["ty"], &UNWIND)?
                == result,
        )?;
        self.end(dead, &value)?;
        Ok((result, id))
    }

    fn result<'a>(&self, site: &'a Value, result: &Value) -> Result<(&'a [Value], &'a [Value])> {
        let switch = &site["kind"]["Switch"];
        let [ok, err] = array(&switch["branches"])? else {
            return Err(FLOW.into());
        };
        require(
            switch["data"]
                == json!({"scrutinee":{"Discriminant":result},"branches":[[
          {"Untagged":{"kind":{"Discriminant":[result["ty"]["Untagged"]["Adt"],0]},
          "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}}},0]],"fallback":1}),
        )?;
        Ok((rows(ok)?, rows(err)?))
    }

    fn setter(&mut self, arm: &[Value]) -> Result<Arm> {
        let [prefix @ .., test, done] = arm else {
            return Err(FLOW.into());
        };
        let (result, conversion) = self.convert(prefix, 3)?;
        let (ok, err) = self.result(test, &result)?;
        let [
            open,
            extract,
            unit_live,
            loan_live,
            reserve,
            arg_live,
            prepare,
            invoke,
            arg_end,
            loan_end,
            unit_end,
            end_value,
            end_result,
        ] = ok
        else {
            return Err(FLOW.into());
        };
        let [discard] = err else {
            return Err(FLOW.into());
        };
        self.end(discard, &result)?;
        let value = self.start(open)?;
        let ty = &value["ty"];
        let (nominal, tags) = dispatch_prefix::checked_tags(
            self.source,
            conversion,
            self.scope.unit,
            &result["ty"],
            ty,
            &self.copy,
        )?;
        let unit = self.start(unit_live)?;
        require(unit["ty"] == *self.scope.unit)?;
        let loan = self.start(loan_live)?;
        self.loan(reserve, &loan)?;
        let arg = self.start(arg_live)?;
        require(arg["ty"] == *ty)?;
        for (step, to, from) in [
            (extract, &value, &field(&result, Some(0), 0, ty)),
            (prepare, &arg, &value),
        ] {
            let witness = &step["kind"]["Assign"][1]["Use"][0]["Copy"][1];
            self.records
                .enums
                .require_copy_operand(parse_type(ty)?.get(), witness)?;
            store(step, to, &json!({"Copy":[from,witness]}))?;
        }
        let id = target(invoke)?;
        require(
            *self.scope.call(
                invoke,
                id,
                1,
                &[moved(&loan), moved(&arg)],
                self.scope.unit,
                &UNWIND,
            )? == unit,
        )?;
        for (row, slot) in [
            (arg_end, &arg),
            (loan_end, &loan),
            (unit_end, &unit),
            (end_value, &value),
            (end_result, &result),
        ] {
            self.end(row, slot)?;
        }
        reject(done)?;
        let setter = declared(self.source, id)?;
        closed(
            self.source,
            setter,
            1,
            &[formal(0, self.model, "Mut"), ty.clone()],
            self.scope.unit,
        )?;
        let body = &setter.body["Structured"];
        let slots = array(&body["locals"]["locals"])?;
        let receiver = local_type(slots, 1)?;
        require(
            !setter.item_meta.attr_info.public
                && local_type(slots, 0)? == self.scope.unit
                && reference(
                    receiver,
                    "Mut",
                    body["bound_body_regions"].as_u64().ok_or(FLOW)?,
                )? == self.model,
        )?;
        let (field, _) = hash_change::check_setter(self.source, setter, ty, &self.records.enums)?;
        Ok(Arm::Set {
            callee: id,
            field,
            nominal,
            tags: tags.into_values().collect(),
        })
    }

    fn arm(&mut self, block: &Value) -> Result<Arm> {
        let steps = rows(block)?;
        if steps.iter().any(|s| s["kind"].get("Switch").is_some()) {
            return self.setter(steps);
        }
        let [start, reserve, arg_live, prepare, invoke, arg_end, loan_end] = steps else {
            return Err(FLOW.into());
        };
        let loan = self.start(start)?;
        self.loan(reserve, &loan)?;
        let arg = self.start(arg_live)?;
        let id = target(invoke)?;
        let callee = declared(self.source, id)?;
        require(!callee.item_meta.attr_info.public)?;
        let (plan, n) = if arg["ty"] == word_ty() {
            self.copy_word(prepare, &arg, 3)?;
            (Arm::ById(id), 1)
        } else {
            require(
                *self
                    .scope
                    .string_reborrow(prepare, &self.local(4)?, self.text)?
                    == arg,
            )?;
            closed(
                self.source,
                callee,
                2,
                &[formal(0, self.model, "Mut"), formal(1, self.text, "Shared")],
                &boolean(),
            )?;
            let plan = schedule::check_body(self.source, id)?;
            let vec = record_field(self.source, self.model, plan.vector_field)?;
            let element = self
                .records
                .vectors
                .element(parse_type(&vec)?.get())?
                .ok_or(FLOW)?;
            let l::Type::Adt(row) = element.get() else {
                return Err(FLOW.into());
            };
            (
                Arm::Append {
                    callee: id,
                    plan,
                    row: row.id,
                },
                2,
            )
        };
        require(
            *self.scope.call(
                invoke,
                id,
                n,
                &[moved(&loan), moved(&arg)],
                &boolean(),
                &UNWIND,
            )? == self.local(0)?,
        )?;
        self.end(arg_end, &arg)?;
        self.end(loan_end, &loan)?;
        Ok(plan)
    }
}

pub(crate) fn check(
    source: &l::Source,
    root: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Dispatch> {
    require(matches!(
        serde_json::from_value::<l::Body>(root.body.clone()),
        Ok(l::Body::Structured(_))
    ))?;
    let body = &root.body["Structured"];
    let slots = array(&body["locals"]["locals"])?;
    let bound = body["bound_body_regions"].as_u64().ok_or(FLOW)?;
    let model = reference(local_type(slots, 1)?, "Mut", bound)?;
    let text = reference(local_type(slots, 4)?, "Shared", bound)?;
    require(
        body["locals"]["arg_count"] == 4
            && *local_type(slots, 0)? == boolean()
            && *local_type(slots, 2)? == word_ty()
            && *local_type(slots, 3)? == word_ty()
            && records.owned_text.canonical_str(parse_type(text)?.get()),
    )?;
    closed(
        source,
        root,
        2,
        &[
            formal(0, model, "Mut"),
            word_ty(),
            word_ty(),
            formal(1, text, "Shared"),
        ],
        &boolean(),
    )?;
    let unit = crate::scalar_core::owned_text::adt(
        records.owned_text.view_unit.ok_or(FLOW)?,
        Some("Tuple"),
    );
    let mut ids = BTreeMap::new();
    schedule::count_statement_ids(&body["body"], &mut ids);
    require(ids.values().all(|n| *n == 1))?;
    let scope = Scope {
        body: &body["body"],
        slots,
        bound,
        unit: &unit,
        ids,
    };
    let mut cx = Context {
        scope,
        source,
        records,
        model,
        text,
        copy: readonly_host_leaf::copy_u32(source)?,
        live: BTreeSet::new(),
    };
    let steps = rows(&body["body"])?;
    let [
        output,
        _,
        _,
        _,
        _,
        _,
        test,
        start,
        extract,
        retire,
        select,
        drop_action,
        tail @ ..,
    ] = steps
    else {
        return Err(FLOW.into());
    };
    marker(output, "StorageLive", 0)?;
    let (result, converter) = cx.convert(&steps[1..6], 2)?;
    let (ok, err) = cx.result(test, &result)?;
    let [end, no, exit @ ..] = err else {
        return Err(FLOW.into());
    };
    require(ok.is_empty())?;
    cx.end(end, &result)?;
    reject(no)?;
    endings(exit, &UNWIND, "Return")?;
    let action = cx.start(start)?;
    let ty = &action["ty"];
    let (selector, tags) =
        dispatch_prefix::checked_tags(source, converter, &unit, &result["ty"], ty, &cx.copy)?;
    store(extract, &action, &moved(&field(&result, Some(0), 0, ty)))?;
    cx.end(retire, &result)?;
    cx.end(drop_action, &action)?;
    endings(tail, &UNWIND, "Return")?;
    let switch = &select["kind"]["Switch"];
    let blocks = array(&switch["branches"])?;
    let labels = array(&switch["data"]["branches"])?;
    require(
        switch["data"]
            == json!({"scrutinee":{"Discriminant":action},"branches":labels,"fallback":null})
            && labels.len() == tags.len()
            && blocks.len() == tags.len()
            && !tags.is_empty(),
    )?;
    let mut seen = BTreeSet::new();
    let mut variants = BTreeSet::new();
    let mut arms = vec![];
    for label in labels {
        let index = label[1].as_u64().ok_or(FLOW)? as usize;
        let variant = label[0]["Untagged"]["kind"]["Discriminant"][1]
            .as_u64()
            .ok_or(FLOW)? as usize;
        require(
            seen.insert(index)
                && variants.insert(variant)
                && *label
                    == json!([
            {"Untagged":{"kind":{"Discriminant":[ty["Untagged"]["Adt"],variant]},"ty":word_ty()}},index]),
        )?;
        arms.push((
            *tags.get(&variant).ok_or(FLOW)?,
            cx.arm(blocks.get(index).ok_or(FLOW)?)?,
        ));
    }
    require(cx.live.len() + 5 == slots.len())?;
    Ok(Dispatch {
        selector,
        model: record(source, model)?.def_id,
        arms,
    })
}
