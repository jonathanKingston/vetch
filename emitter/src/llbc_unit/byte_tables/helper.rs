//! Only a safe one-argument computation can be run at compile time. The
//! evaluator is shared Core, with both the input domain and each run bounded.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Slot {
    Dead,
    Live,
    Ready,
}
#[derive(Clone)]
struct State<'a> {
    types: &'a [Value],
    copy: &'a Value,
    slots: Vec<Slot>,
}

impl State<'_> {
    fn local(&self, p: &Value) -> Result<usize> {
        let n = id(&p["kind"]["Local"])?;
        let ty = self.types.get(n).ok_or(HELPER)?;
        require(
            *p == raw_local(n, ty) && self.slots[n] != Slot::Dead,
            HELPER,
        )?;
        Ok(n)
    }

    fn operand(&mut self, op: &Value) -> Result<Value> {
        if let Some(place) = op.get("Move") {
            let i = self.local(place)?;
            require(
                *op == json!({"Move":place}) && self.slots[i] == Slot::Ready,
                HELPER,
            )?;
            self.slots[i] = Slot::Live;
            Ok(self.types[i].clone())
        } else if let Some(c) = op.get("Copy") {
            let i = self.local(&c[0])?;
            require(
                *op == json!({"Copy":[c[0],self.copy]})
                    && self.slots[i] == Slot::Ready
                    && self.types[i] == byte(),
                HELPER,
            )?;
            Ok(byte())
        } else {
            parse_byte(op)?;
            Ok(byte())
        }
    }

    fn value(&mut self, v: &Value) -> Result<Value> {
        if let Some(op) = v.get("Use") {
            require(*v == use_(op[0].clone()), HELPER)?;
            return self.operand(&op[0]);
        }
        let op = &v["BinaryOp"];
        require(
            *v == json!({"BinaryOp":[op[0],op[1],op[2]]})
                && self.operand(&op[1])? == byte()
                && self.operand(&op[2])? == byte(),
            HELPER,
        )?;
        if op[0] == json!({"Add":"Panic"}) || op[0] == json!({"Sub":"Panic"}) {
            return Ok(byte());
        }
        require(
            matches!(
                op[0].as_str(),
                Some("Eq" | "Ne" | "Le" | "Lt" | "Ge" | "Gt")
            ),
            HELPER,
        )?;
        Ok(boolean())
    }

    // Statically check storage and witnesses even on never-selected branches.
    fn block(&mut self, block: &Value, seen: &mut Seen, depth: usize) -> Result<bool> {
        let count = block["statements"].as_array().ok_or(HELPER)?.len();
        require(depth <= 16 && seen.statements.len() + count <= 512, HELPER)?;
        let rows = seen.rows(block, count)?;
        for (pos, k) in rows.into_iter().enumerate() {
            if k == "Return" {
                require(pos + 1 == count && self.slots[0] == Slot::Ready, HELPER)?;
                return Ok(true);
            } else if let Some(l) = k.get("StorageLive") {
                let i = id(l)?;
                require(
                    *k == live(i) && self.slots.get(i) == Some(&Slot::Dead),
                    HELPER,
                )?;
                self.slots[i] = Slot::Live;
            } else if let Some(l) = k.get("StorageDead") {
                let i = id(l)?;
                require(
                    *k == dead(i) && self.slots.get(i).is_some_and(|s| *s != Slot::Dead),
                    HELPER,
                )?;
                self.slots[i] = Slot::Dead;
            } else if let Some(assign) = k.get("Assign") {
                let i = self.local(&assign[0])?;
                require(
                    i != 1
                        && *k == json!({"Assign":[assign[0],assign[1]]})
                        && self.value(&assign[1])? == self.types[i],
                    HELPER,
                )?;
                self.slots[i] = Slot::Ready;
            } else {
                let sw = &k["Switch"];
                let condition = &sw["data"]["scrutinee"]["Value"];
                let arms = &sw["branches"];
                require(
                    arms.as_array().is_some_and(|a| a.len() == 2)
                        && self.operand(condition)? == boolean()
                        && *k
                            == json!({"Switch":{"data":{"scrutinee":{"Value":condition},"branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean()}},1]],"fallback":0},"branches":arms}}),
                    HELPER,
                )?;
                let mut other = self.clone();
                let left = self.block(&arms[0], seen, depth + 1)?;
                let right = other.block(&arms[1], seen, depth + 1)?;
                if left && right {
                    require(pos + 1 == count, HELPER)?;
                    return Ok(true);
                }
                if left {
                    *self = other
                } else if !right {
                    for (a, b) in self.slots.iter_mut().zip(other.slots) {
                        require((*a == Slot::Dead) == (b == Slot::Dead), HELPER)?;
                        if b == Slot::Live {
                            *a = Slot::Live;
                        }
                    }
                }
            }
        }
        Ok(false)
    }
}

pub(super) fn evaluate(
    table: &Table<'_>,
    n: usize,
    records: &RecordContext<'_>,
) -> Result<Vec<u8>> {
    let helper = table
        .source
        .translated
        .fun_decls
        .get(n)
        .and_then(Option::as_ref)
        .ok_or(HELPER)?;
    require(
        helper.def_id == n && !records.storage_plans.contains_key(&n),
        HELPER,
    )?;
    scalar_function(table.source, helper)?;
    let body = &helper.body["Structured"];
    let vars = body["locals"]["locals"].as_array().ok_or(HELPER)?;
    require((2..=128).contains(&vars.len()), HELPER)?;
    let types: Vec<_> = vars.iter().map(|l| l["ty"].clone()).collect();
    require(
        types[..2] == [byte(), byte()] && types.iter().all(|t| *t == byte() || *t == boolean()),
        HELPER,
    )?;
    locals(body, 0, 1, &types, &[1])?;
    let mut state = State {
        types: &types,
        copy: &table.copy_byte,
        slots: vec![Slot::Dead; types.len()],
    };
    state.slots[1] = Slot::Ready;
    require(state.block(&body["body"], &mut Seen::default(), 0)?, HELPER)?;
    let profile = records.shared_profile.ok_or(HELPER)?;
    let core = crate::scalar_core::lower_raw(helper, &BTreeMap::new(), records)?
        .validate(profile)
        .map_err(|_| HELPER)?;
    (0..table.length)
        .map(|i| {
            let arg = c::Value::UInt {
                ty: c::UInt::U8,
                value: i as u64,
            };
            match core.execute_with_fuel(&[arg], 1024) {
                Ok(c::Value::UInt {
                    ty: c::UInt::U8,
                    value,
                }) => u8::try_from(value).map_err(|_| HELPER.into()),
                _ => Err(
                    "constant byte table helper can trap or exceed its evaluation budget".into(),
                ),
            }
        })
        .collect()
}
