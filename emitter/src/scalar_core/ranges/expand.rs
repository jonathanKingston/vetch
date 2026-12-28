//! Emit only ordinary scalar assignments and control flow. Generated
//! temporaries reuse the already-proved private iterator slots.
use super::{Setup, evidence, id, place};
use serde_json::{Value, json};
use std::collections::BTreeSet;

fn assign(dest: &Value, expression: Value) -> Value {
    json!({"kind":{"Assign":[dest,expression]}})
}

fn copy(place: &Value) -> Value {
    json!({"Copy":[place,null]})
}

fn select(active: &Value, no: Vec<Value>, yes: Vec<Value>) -> Value {
    let tag = json!({"Untagged":{"kind":{"Bool":false},"ty":{"Untagged":{"Scalar":"Bool"}}}});
    json!({"kind":{"Switch":{
        "data":{"scrutinee":{"Value":copy(active)},"branches":[[tag,0]],"fallback":1},
        "branches":[{"statements":no},{"statements":yes}]
    }}})
}

pub(super) struct State {
    pub(super) cursor: Value,
    pub(super) end: Value,
    pub(super) active: Value,
    pub(super) saved: Value,
    pub(super) temporary: Value,
    pub(super) index: Value,
}

fn binary(dest: &Value, op: Value, left: Value, right: Value) -> Value {
    assign(dest, json!({"BinaryOp":[op,left,right]}))
}

fn use_value(dest: &Value, src: Value) -> Value {
    assign(dest, json!({"Use":[src,"Yes"]}))
}

fn unsigned_literal(width: &str, n: &str) -> Value {
    json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":[width,n]}},"ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}}}}})
}

fn cast(dest: &Value, src: &Value) -> Value {
    assign(
        dest,
        json!({"UnaryOp":[{"Cast":dest["ty"]["Untagged"]},copy(src)]}),
    )
}

impl Setup {
    pub(super) fn adapter(&self, name: &str) -> Option<Value> {
        self.adapters
            .iter()
            .find(|a| a.name == name)
            .map(|a| place(a.input, &evidence::usize_type()))
    }
}

impl State {
    fn compare(&self, inclusive: bool) -> Value {
        binary(
            &self.active,
            json!(if inclusive { "Le" } else { "Lt" }),
            copy(&self.cursor),
            copy(&self.end),
        )
    }

    // The cursor, limit and adapter state stay private. Move the retired
    // temporaries' StorageDead markers after the loop; retain all other effects.
    pub(super) fn emit_setup(
        &self,
        plan: &Setup,
        prefix: &mut Vec<Value>,
        roles: &BTreeSet<usize>,
    ) -> Option<Vec<Value>> {
        let pos = prefix.len().checked_sub(4)?;
        let mut retire = vec![];
        let tail = prefix.split_off(plan.at);
        for (offset, stmt) in tail.into_iter().enumerate() {
            let i = plan.at + offset;
            if i == plan.at {
                prefix.push(use_value(&self.cursor, plan.start.clone()));
                prefix.push(use_value(&self.end, plan.end.clone()));
            } else if i == pos {
                // IntoIterator for Iterator is the identity.
            } else if i == pos + 3 {
                prefix.push(self.compare(plan.range.inclusive));
            } else if let Some(adapter) = plan.adapters.iter().find(|s| s.at == i) {
                let state = place(adapter.input, &evidence::usize_type());
                if let Some(step) = &adapter.stride {
                    // Rust StepBy stores step - 1 and panics for 0, including
                    // for empty ranges. Keep the checked subtraction here.
                    prefix.push(binary(
                        &state,
                        json!({"Sub":"Panic"}),
                        step.clone(),
                        unsigned_literal("Usize", "1"),
                    ));
                } else if adapter.name == "enumerate" {
                    prefix.push(use_value(&state, unsigned_literal("Usize", "0")));
                }
            } else if i > plan.at
                && let Some(n) = id(&stmt["kind"]["StorageDead"])
                && roles.contains(&n)
            {
                let own = i == pos + 1 || plan.adapters.iter().any(|s| s.input == n && s.at < i);
                if !own || retire.iter().any(|s: &Value| s["kind"] == stmt["kind"]) {
                    return None;
                }
                retire.push(stmt);
            } else if i < pos
                && id(&stmt["kind"]["StorageLive"]).is_some_and(|n| roles.contains(&n))
            {
                return None;
            } else {
                prefix.push(stmt);
            }
        }
        if retire.len() != 1 + plan.adapters.len() {
            return None;
        }
        Some(retire)
    }

    pub(super) fn emit_loop(
        &self,
        plan: &Setup,
        body: &mut Vec<Value>,
        opt: &Value,
        payloads: usize,
    ) -> Option<()> {
        let mut generated = vec![select(
            &self.active,
            vec![json!({"kind":{"Break":0}})],
            vec![],
        )];
        if payloads > 0 {
            let inner = json!({"kind":{"Projection":[opt,{"Field":[1,0]}]},
                "ty":opt["ty"]["Untagged"]["Adt"]["generics"]["types"][0]});
            let enumerated = plan.adapter("enumerate").is_some();
            for binding in 0..payloads {
                // Destructuring emits a StorageLive and a copy for each
                // present binding. Wildcards omit that field entirely.
                let source = body
                    .get_mut(9 + 2 * binding)?
                    .pointer_mut("/kind/Assign/1/Use/0/Copy/0")?;
                let (expected, replacement) = if enumerated {
                    let field = id(&source["kind"]["Projection"][1]["Field"][1])?;
                    if field > 1 || (payloads == 2 && field != binding) {
                        return None;
                    }
                    let saved = if field == 0 { &self.index } else { &self.saved };
                    (
                        json!({"kind":{"Projection":[inner,{"Field":[null,field]}]},"ty":saved["ty"]}),
                        saved,
                    )
                } else {
                    (inner.clone(), &self.saved)
                };
                if *source != expected {
                    return None;
                }
                *source = replacement.clone();
            }
        }
        // Advance before executing the user's body so break and continue
        // preserve Rust semantics. Inclusive ranges never form MAX+1/MIN-1.
        if let Some(extra) = plan.adapter("step_by") {
            self.step_by(&mut generated, &extra, plan.range.inclusive);
        } else {
            let backwards = plan.adapter("rev").is_some();
            let position = if backwards { &self.end } else { &self.cursor };
            let op = if backwards {
                json!({"Sub":"Panic"})
            } else {
                json!({"Add":"Panic"})
            };
            let one = json!({"Const":{"Untagged":{"kind":{"Integer":plan.range.one},"ty":plan.range.elem}}});
            let advance = binary(position, op, copy(position), one);
            let save = use_value(&self.saved, copy(position));
            let refresh = self.compare(false);
            if plan.range.inclusive {
                generated.extend([save, refresh, select(&self.active, vec![], vec![advance])]);
            } else if backwards {
                generated.extend([advance, save, refresh]);
            } else {
                generated.extend([save, advance, refresh]);
            }
        }
        if let Some(counter) = plan.adapter("enumerate") {
            generated.push(use_value(&self.index, copy(&counter)));
            generated.push(binary(
                &counter,
                json!({"Add":"Panic"}),
                copy(&counter),
                unsigned_literal("Usize", "1"),
            ));
        }
        generated.push(body[6].clone());
        body.splice(3..8, generated);
        Some(())
    }

    // Compare the extra step count against the number of remaining values
    // in usize before narrowing to u32. A huge stride simply exhausts.
    fn step_by(&self, body: &mut Vec<Value>, extra: &Value, inclusive: bool) {
        let sub = json!({"Sub":"Panic"});
        let add = json!({"Add":"Panic"});
        let one = unsigned_literal("U32", "1");
        let tmp = &self.temporary;
        body.push(use_value(&self.saved, copy(&self.cursor)));
        body.push(binary(
            tmp,
            sub.clone(),
            copy(&self.end),
            copy(&self.cursor),
        ));
        if !inclusive {
            body.push(binary(tmp, sub, copy(tmp), one.clone()));
        }
        body.push(cast(&self.index, tmp));
        body.push(binary(
            &self.active,
            json!("Lt"),
            copy(extra),
            copy(&self.index),
        ));
        body.push(select(
            &self.active,
            vec![],
            vec![
                cast(tmp, extra),
                binary(tmp, add.clone(), copy(tmp), one),
                binary(&self.cursor, add, copy(&self.cursor), copy(tmp)),
            ],
        ));
    }
}
