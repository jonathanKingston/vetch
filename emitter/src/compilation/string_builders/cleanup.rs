//! Validate each conditional release against its actual source type and
//! each unwind against the owners still in scope at that operation.
use super::*;

impl Frame<'_, '_> {
    fn release(&self, step: &Value, i: usize) -> Result<()> {
        let d = &step["Drop"];
        let ptr = &d["fn_ptr"];
        if *step
            != json!({"Drop":{"place":slot(i,self.ty(i)?),"kind":"Conditional","fn_ptr":ptr,"on_unwind":d["on_unwind"]}})
        {
            return Err(CLEANUP.into());
        }
        if self.ty(i)? == self.context.string {
            let r = &ptr["generics"]["regions"][0];
            self.region(r)?;
            if *ptr != json!({"kind":{"Fun":self.context.glue},"generics":args(json!([r]))}) {
                return Err(CLEANUP.into());
            }
        } else {
            let adt = serde_json::from_value(self.ty(i)?["Untagged"]["Adt"].clone())
                .map_err(|_| CLEANUP)?;
            if !self
                .context
                .releases
                .accepts(&adt, ptr, &d["kind"], self.bound as u64)?
            {
                return Err(CLEANUP.into());
            }
        }
        Ok(())
    }

    fn tail(&self, steps: &[&Value], nested: bool) -> Result<()> {
        let (last, deaths) = steps.split_last().ok_or(CLEANUP)?;
        let deaths = if self.product.is_some() {
            // The helper's checked u32 addition reserves a live temporary
            // at entry. It is retired on the normal and exceptional tails.
            let first = &self.block["statements"][1]["kind"];
            let id = index(&first["StorageLive"])?;
            if self.ty(id)? != &word()
                || deaths.first().copied() != Some(&json!({"StorageDead":id}))
            {
                return Err(CLEANUP.into());
            }
            &deaths[1..]
        } else {
            deaths
        };
        if deaths.len() != self.args
            || deaths
                .iter()
                .zip((1..=self.args).rev())
                .any(|(step, id)| **step != json!({"StorageDead":id}))
        {
            return Err(CLEANUP.into());
        }
        if nested {
            let id =
                l::generated_destruct::panic_in_cleanup(self.context.source)?.ok_or(CLEANUP)?;
            if **last
                != json!({"UnwindTerminate":["InCleanup",{"id":id,"generics":args(json!([]))}]})
            {
                return Err(CLEANUP.into());
            }
        } else if **last != "UnwindResume" {
            return Err(CLEANUP.into());
        }
        Ok(())
    }

    pub(super) fn cleanup(&self, block: &Value, owners: &[usize]) -> Result<()> {
        let steps = kinds(block)?;
        let mut rest = steps.as_slice();
        for &owner in owners.iter().rev() {
            let (step, tail) = rest.split_first().ok_or(CLEANUP)?;
            self.release(step, owner)?;
            self.tail(&kinds(&step["Drop"]["on_unwind"])?, true)?;
            rest = tail;
        }
        self.tail(rest, false)
    }

    pub(super) fn drop_owner(&self, step: &Value, state: &mut State) -> Result<()> {
        let owner = state.owners.pop().ok_or(CLEANUP)?;
        if state.values.contains_key(&owner) {
            return Err(CLEANUP.into());
        }
        self.release(step, owner)?;
        // Immediately after a move into the initial record, its source
        // temporary is vacated before the destination is activated.
        let initializing = matches!(state.owners.as_slice(),[record] if state.values.get(record)==Some(&Binding::Product));
        self.cleanup(
            &step["Drop"]["on_unwind"],
            if initializing { &[] } else { &state.owners },
        )
    }
}
