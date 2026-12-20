//! Closed, host-free dispatches whose successful branches each perform
//! exactly one u32 write. Prefix, constructor, tag conversion, reborrows,
//! unwind paths and direct-callee identities come from the original LLBC.
use super::*;
use crate::scalar_core::{RecordContext, wire_drop::Releases};

const BAD: &str = "scalar dispatch requires one checked field write per successful arm";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Input {
    Handle,
    Literal(u32),
}
pub(crate) struct Writes {
    pub(crate) receiver: l::Id,
    pub(crate) arms: Vec<(u32, usize, Input)>,
}

fn deref(scope: &Scope<'_>, local: l::Id, ty: &Value, mode: &str) -> Result<Value> {
    let slot = scope.ty(local)?;
    let region = &slot["Untagged"]["Ref"][0];
    if !wire_views::body_region(region, scope.region_count)
        || *slot != json!({"Untagged":{"Ref":[region,ty,mode]}})
    {
        return Err(BAD.into());
    }
    Ok(json!({"kind":{"Projection":[scope.place(local)?,"Deref"]},"ty":ty}))
}

fn field(base: &Value, index: usize) -> Value {
    json!({"kind":{"Projection":[base,{"Field":[null,index]}]},"ty":u32_type()})
}

struct ArmScope<'a> {
    fields: &'a [Value],
    event: &'a Value,
    copy: &'a Value,
    unit: &'a Value,
}

impl ArmScope<'_> {
    fn done(&self, scope: &Scope<'_>, s: &Value) -> Result<()> {
        if scope.ty(0)? != self.unit
            || s["kind"] != json!({"Assign":[scope.place(0)?,scope.aggregate(self.unit,None,&[])]})
        {
            return Err(BAD.into());
        }
        Ok(())
    }
    fn destination(&self, receiver: &Value, store: &Value, value: &Value) -> Result<usize> {
        let index =
            id(&store["kind"]["Assign"][0]["kind"]["Projection"][1]["Field"][1]).ok_or(BAD)?;
        if self.fields.get(index).is_none_or(|f| f["ty"] != u32_type())
            || store["kind"] != json!({"Assign":[field(receiver,index),{"Use":[value,"Yes"]}]})
        {
            return Err(BAD.into());
        }
        Ok(index)
    }
    fn transfer(
        &self,
        scope: &Scope<'_>,
        receiver: &Value,
        event: &Value,
        steps: [&Value; 4],
    ) -> Result<usize> {
        let [start, load, store, end] = steps;
        let local = live(start)?;
        let slot = scope.place(local)?;
        if local == 0
            || slot["ty"] != u32_type()
            || load["kind"]
                != json!({"Assign":[slot,{"Use":[{"Copy":[field(event,0),self.copy]},"Yes"]}]})
            || !lifetime(end, "StorageDead", local)
        {
            return Err(BAD.into());
        }
        self.destination(receiver, store, &json!({"Move":slot}))
    }
    fn inline(
        &self,
        scope: &Scope<'_>,
        receiver: &Value,
        event: &Value,
        steps: &[Value],
    ) -> Result<(usize, Input)> {
        match steps {
            [start, load, store, done, dead] => {
                self.done(scope, done)?;
                let index = self.transfer(scope, receiver, event, [start, load, store, dead])?;
                Ok((index, Input::Handle))
            }
            [store, done] => {
                self.done(scope, done)?;
                let word=store["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
                   .as_str().and_then(|s|s.parse::<u32>().ok()).ok_or(BAD)?;
                let literal = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",word.to_string()]}},"ty":u32_type()}}});
                Ok((
                    self.destination(receiver, store, &literal)?,
                    Input::Literal(word),
                ))
            }
            _ => Err(BAD.into()),
        }
    }

    fn delegated(&self, target: &l::Declaration, ty: &Value) -> Result<usize> {
        let scope = Scope::parse(target, 2)?;
        let [entry, start, load, store, dead, done, exit @ ..] = scope.steps else {
            return Err(BAD.into());
        };
        let r = &scope.ty(1)?["Untagged"]["Ref"][0];
        if target.item_meta.attr_info.public
            || scope.locals.len() != 4
            || r == &scope.ty(2)?["Untagged"]["Ref"][0]
            || !lifetime(entry, "StorageLive", 0)
            || !retirement(exit, &[2, 1], "Return")
        {
            return Err(BAD.into());
        }
        distinct(
            scope
                .steps
                .iter()
                .map(identity)
                .collect::<Result<Vec<_>>>()?,
            BAD,
        )?;
        let receiver = deref(&scope, 1, ty, "Mut")?;
        let event = deref(&scope, 2, self.event, "Shared")?;
        self.done(&scope, done)?;
        self.transfer(&scope, &receiver, &event, [start, load, store, dead])
    }
}

pub(crate) fn check(
    source: &l::Source,
    root: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Writes> {
    Ok(check_with_dispatch(source, root, records)?.0)
}

// A functional caller also needs the original callee identities and match sites.
// Keep the validated prefix together with the write plan that used it.
pub(crate) fn check_with_dispatch(
    source: &l::Source,
    root: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<(Writes, direct_arms::Dispatch)> {
    let receipt = direct_arms::check(source, root)?;
    let p = &receipt.prefix;
    let scope = Scope::parse(root, 3)?;
    let ty = &scope.ty(p.receiver)?["Untagged"]["Ref"][1];
    let (nominal, fields) = nominals::product(source, ty)?;
    let adt: l::Untagged<l::Type> = serde_json::from_value(ty.clone()).map_err(|_| BAD)?;
    let l::Type::Adt(adt) = adt.get() else {
        return Err(BAD.into());
    };
    Releases::require_trivial_element(source, records, adt)?;
    if nominal.def_id != p.record
        || p.record == p.event_nominal
        || p.event_field != 0
        || p.arms.is_empty()
    {
        return Err(BAD.into());
    }
    let receiver = deref(&scope, p.receiver, ty, "Mut")?;
    let event = scope.place(p.event)?;
    let copy = readonly_host_leaf::copy_u32(source)?;
    let arm_scope = ArmScope {
        fields,
        event: scope.ty(p.event)?,
        copy: &copy,
        unit: scope.ty(0)?,
    };
    let switch = scope
        .steps
        .iter()
        .find(|s| s["id"] == p.dispatch)
        .ok_or(BAD)?;
    let mut arms = vec![];
    for arm in &p.arms {
        let (index, value) = if let Some(direct) = receipt.direct.get(&arm.tag) {
            if direct.literal.is_some() {
                return Err(BAD.into());
            }
            let target = nominals::function(source, direct.declaration)?;
            (arm_scope.delegated(target, ty)?, Input::Handle)
        } else {
            let block = &switch["kind"]["Switch"]["branches"][arm.branch];
            arm_scope.inline(&scope, &receiver, &event, statements(block)?)?
        };
        arms.push((arm.tag, index, value));
    }
    Ok((
        Writes {
            receiver: p.record,
            arms,
        },
        receipt,
    ))
}
