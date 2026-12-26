//! Conditional drops for allocation-only records and evaluation temporaries.
//! A partially moved owner still has its conditional cleanup slot.
use super::*;

impl Lower<'_, '_> {
    fn release(&self, d: &Value, i: usize) -> Result<()> {
        if d["place"] != slot(i, &self.rows[i]["ty"])
            || *d
                != json!({"place":d["place"],"fn_ptr":d["fn_ptr"],"kind":"Conditional","on_unwind":d["on_unwind"]})
        {
            return Err(CLEANUP.into());
        }
        let ptr = &d["fn_ptr"];
        if self.rows[i]["ty"] == *self.owner {
            let adt = serde_json::from_value(self.owner["Untagged"]["Adt"].clone())
                .map_err(|_| CLEANUP)?;
            if !self
                .release
                .accepts(&adt, ptr, &d["kind"], self.bound as u64)?
            {
                return Err(CLEANUP.into());
            }
        } else {
            let glue = self.records.owned_text.standard_destructor(self.source)?;
            let r = &ptr["generics"]["regions"][0];
            self.region(r)?;
            if self.rows[i]["ty"] != *self.field
                || *ptr != json!({"kind":{"Fun":glue},"generics":args(json!([r]))})
            {
                return Err(CLEANUP.into());
            }
        }
        Ok(())
    }
    fn end(&self, steps: &[&Value], nested: bool) -> Result<()> {
        let Some((last, releases)) = steps.split_last() else {
            return Err(CLEANUP.into());
        };
        if releases.len() != self.count
            || releases
                .iter()
                .zip((1..=self.count).rev())
                .any(|(r, i)| **r != json!({"StorageDead":i}))
        {
            return Err(CLEANUP.into());
        }
        if nested {
            let id = index(&last["UnwindTerminate"][1]["id"])?;
            let d = nominals::function(self.source, id)?;
            if d.item_meta.is_local
                || d.item_meta.is_extern
                || d.item_meta.lang_item.as_deref() != Some("PanicInCleanup")
                || d.body != "Opaque"
                || **last
                    != json!({"UnwindTerminate":["InCleanup",{"id":id,"generics":args(json!([]))}]})
            {
                return Err(CLEANUP.into());
            }
        } else if **last != "UnwindResume" {
            return Err(CLEANUP.into());
        }
        Ok(())
    }
    pub(super) fn cleanup(&self, block: &Value, pending: Option<usize>) -> Result<()> {
        let steps = kinds(block)?;
        let mut rest = steps.as_slice();
        for (i, value) in self.values.iter().enumerate().rev() {
            if i == 0
                || Some(i) == pending
                || !matches!(value, Some(Binding::Record(_) | Binding::Scalar(_)))
            {
                continue;
            }
            let (first, tail) = rest.split_first().ok_or(CLEANUP)?;
            let d = &first["Drop"];
            if **first != json!({"Drop":d}) {
                return Err(CLEANUP.into());
            }
            self.release(d, i)?;
            self.end(&kinds(&d["on_unwind"])?, true)?;
            rest = tail;
        }
        self.end(rest, false)
    }
    pub(in super::super) fn drop_owner(&mut self, d: &Value) -> Result<()> {
        let i = self.local(&d["place"])?;
        // Charon keeps the conditional temporary drop immediately after
        // moving a field into a newly initialized local product. Its
        // unwind schedule predates the destination's ownership.
        if let Some((from, to)) = self.pending_move.take() {
            if i != from || self.values[i].is_some() {
                return Err(CLEANUP.into());
            }
            self.release(d, i)?;
            return self.cleanup(&d["on_unwind"], Some(to));
        }

        if !matches!(
            self.values[i].take(),
            Some(Binding::Record(_) | Binding::Scalar(_))
        ) {
            return Err(CLEANUP.into());
        }
        self.release(d, i)?;
        self.cleanup(&d["on_unwind"], None)
    }
}
