//! A scalar shared reborrow can be passed to a local, checked read-only
//! identity helper. Retain its original Copy witness, at the actual call.
use super::*;

impl Context<'_> {
    fn read_operand(&self, id: usize, ty: &Value, p: &Value) -> Result<Value> {
        let d = &self.table["fun_decls"][id];
        checked_item(d)?;
        let b = &d["body"]["Structured"];
        let locals = array(&b["locals"]["locals"])?;
        let [ret, arg] = locals else {
            return Err(REFUSAL.into());
        };
        let [live, assign, dead, done] = array(&b["body"]["statements"])? else {
            return Err(REFUSAL.into());
        };
        let src = &assign["kind"]["Assign"][1]["Use"][0]["Copy"];
        let deref = json!({"kind":{"Projection":[place(1,&arg["ty"]),"Deref"]},"ty":ty});
        if d["def_id"] != id
            || d["src"] != "Normal"
            || d["generics"] != lifetime_parameters()
            || d["signature"]
                != json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
                "inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}},ty,"Shared"]}}],"output":ty})
            || b["locals"]["arg_count"] != 1
            || ret["index"] != 0
            || ret["ty"] != *ty
            || arg["index"] != 1
            || !scoped(&arg["ty"], ty, index(&b["bound_body_regions"])?, "Shared")
            || live["kind"] != json!({"StorageLive":0})
            || assign["kind"]
                != json!({"Assign":[place(0,ty),{"Use":[{"Copy":[deref,src[1]]},"Yes"]}]})
            || dead["kind"] != json!({"StorageDead":1})
            || done["kind"] != "Return"
        {
            return Err(REFUSAL.into());
        }
        storage::primitive_copy(self.table, ty, &src[1])?;
        Ok(json!({"Copy":[p,src[1]]}))
    }

    pub(super) fn fold_reads(&self, body: &mut Value, inner: &Value) -> Result<()> {
        let b = &body["body"]["statements"];
        let mut reads = vec![];
        let locals = array(&body["locals"]["locals"])?;
        let bound = index(&body["bound_body_regions"])?;
        for (i, pair) in array(b)?.windows(2).enumerate() {
            let a = &pair[0]["kind"]["Assign"];
            let Some(borrow) = a[1].get("Ref") else {
                continue;
            };
            let temp = slot(locals, &a[0])?;
            let c = &pair[1]["kind"]["Call"];
            let id = index(&c["call"]["func"]["Regular"]["kind"]["Fun"])?;
            site::check_call(c, id, bound, locals.len())?;
            if !simple(inner)
                || temp <= index(&body["locals"]["arg_count"])?
                || site::occurrences(b, temp) != 2
                || !scoped(&a[0]["ty"], inner, bound, "Shared")
                || borrow
                    != &json!({"place":{"kind":{"Projection":[place(1,&locals[1]["ty"]),"Deref"]},"ty":inner},
                    "kind":"Shared","ptr_metadata":borrow_metadata()})
                || c["call"]["args"] != json!([{"Move":a[0]}])
                || c["dest"]["ty"] != *inner
                || slot(locals, &c["dest"])? == temp
            {
                return Err(REFUSAL.into());
            }
            let copy = self.read_operand(id, inner, &borrow["place"])?;
            reads.push((i, temp, copy, c["dest"].clone()));
        }
        for (i, temp, copy, dest) in reads {
            let p = place(temp, inner);
            body["locals"]["locals"][temp]["ty"] = inner.clone();
            let steps = &mut body["body"]["statements"];
            steps[i]["kind"] = json!({"Assign":[p,{"Use":[copy,"Yes"]}]});
            steps[i + 1]["kind"] = json!({"Assign":[dest,{"Use":[{"Move":p},"Yes"]}]});
        }
        Ok(())
    }
}
