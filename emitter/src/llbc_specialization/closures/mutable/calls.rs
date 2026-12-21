//! Track each exclusive receiver loan from creation through exactly one
//! invocation. The same adapter handles calls in the owner and in helpers.
use super::*;

pub(super) struct Calls {
    pub remaining: usize,
    bound: usize,
    receiver: Option<usize>,
    packs: BTreeSet<usize>,
    argument: Option<(usize, Vec<Value>)>,
}

impl Calls {
    pub(super) fn new(statements: &[Value], method: usize, bound: usize) -> Result<Self> {
        // Unit values and zero-argument packs have identical tuple types.
        // Only erase slots actually passed as RustCall argument packs.
        let nested = statements
            .iter()
            .filter_map(|s| s["kind"]["Loop"]["statements"].as_array())
            .flatten();
        let mut packs = BTreeSet::new();
        for s in statements.iter().chain(nested) {
            let c = &s["kind"]["Call"]["call"];
            if c["func"]["Regular"]["kind"]["Fun"] == method
                && !packs.insert(index(&c["args"][1]["Move"]["kind"]["Local"])?)
            {
                return Err("reused mutable closure argument tuple".into());
            }
        }
        Ok(Self {
            remaining: packs.len(),
            packs,
            bound,
            receiver: None,
            argument: None,
        })
    }
    pub(super) fn pack(&self, n: usize) -> bool {
        self.packs.contains(&n)
    }
    pub(super) fn active(&self, n: usize) -> bool {
        self.receiver == Some(n) || self.argument.as_ref().is_some_and(|(i, _)| *i == n)
    }

    pub(super) fn step(
        &mut self,
        cx: &mut Builder<'_>,
        scope: &Scope<'_>,
        env: usize,
        k: &Value,
        out: &mut Vec<Value>,
    ) -> Result<bool> {
        let ls = scope.source;
        if self.remaining == 0 {
            return Ok(false);
        }
        if let Some(mark) = scope.storage(k)? {
            if ["StorageLive", "StorageDead"]
                .iter()
                .any(|op| index(&k[*op]).is_ok_and(|n| self.active(n)))
            {
                return Err(ALIAS.into());
            }
            out.extend(mark);
            return Ok(true);
        }
        if let Some(c) = k.get("Call")
            && c["call"]["func"]["Regular"]["kind"]["Fun"] == cx.closure.method
        {
            cleanup(c, ls.len())?;
            let [a, b] = array(&c["call"]["args"])? else {
                return Err(INVALID.into());
            };
            let (pack, input) = self.argument.take().ok_or(INVALID)?;
            let dest = scope.mapped(&c["dest"])?;
            let g = &c["call"]["func"]["Regular"]["generics"];
            if Some(local_id(ls, &a["Move"])?) != self.receiver.take()
                || local_id(ls, &b["Move"])? != pack
                || c["dest"]["ty"] != cx.closure.result
                || !regions(g, cx.closure.lifetimes + 1, self.bound)
                || cx.captures.iter().any(|p| overlap(&dest, p))
            {
                return Err("invalid mutable closure invocation".into());
            }
            cx.callback(&dest, &input, out)?;
            for p in input.iter().rev() {
                out.push(json!({"kind":{"StorageDead":p["kind"]["Local"]}}));
            }
            self.remaining -= 1;
            return Ok(true);
        }
        if self.argument.is_some() {
            return Err("mutable closure argument must be immediate".into());
        }
        let Some(a) = k.get("Assign") else {
            if self.receiver.is_some() {
                return Err(ALIAS.into());
            }
            return Ok(false);
        };
        let Ok(dst) = local_id(ls, &a[0]) else {
            return Ok(false);
        };
        let ty = &a[0]["ty"];
        if let Some(r) = a[1].get("Ref")
            && r["place"]["kind"]["Local"] == env
        {
            let parts = &ty["Untagged"]["Ref"];
            let adt = &parts[1]["Untagged"]["Adt"];
            if self.receiver.replace(dst).is_some()
                || local_id(ls, &r["place"])? != env
                || r["kind"] != "Mut"
                || parts[2] != "Mut"
                || adt["id"] != ls[env]["ty"]["Untagged"]["Adt"]["id"]
                || !adt["builtin"].is_null()
                || !region(&parts[0], self.bound)
                || !regions(&adt["generics"], cx.closure.lifetimes, self.bound)
                || !metadata(cx.t, r)
            {
                return Err(ALIAS.into());
            }
            return Ok(true);
        }
        if self.pack(dst) {
            let agg = &a[1]["Aggregate"];
            let ops = array(&agg[1])?;
            let fields = array(&ty["Untagged"]["Adt"]["generics"]["types"])?;
            if self.receiver.is_none()
                || *ty != cx.closure.tuple
                || fields.len() != ops.len()
                || agg[0] != json!({"Adt":[ty["Untagged"]["Adt"],null,null]})
            {
                return Err(INVALID.into());
            }
            let mut inputs = vec![];
            for (op, field) in ops.iter().zip(fields) {
                let mut operand = op.clone();
                scope.rename(&mut operand)?;
                let mut local = ls[dst].clone();
                local["ty"] = field.clone();
                let input = cx.fresh(&local)?;
                out.push(json!({"kind":{"StorageLive":input["kind"]["Local"]}}));
                out.push(json!({"kind":{"Assign":[input,{"Use":[operand,"Yes"]}]}}));
                inputs.push(input);
            }
            self.argument = Some((dst, inputs));
            return Ok(true);
        }
        Ok(false)
    }
}
