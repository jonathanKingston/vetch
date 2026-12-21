//! Second, private specialization of the checked LLBC flow. Never export
//! a WireRecord, or pack one into a Core owned record. Only the public JS
//! wrapper may pass a checked argument identity to these kernels.
use super::*;
mod functional;
mod group;
mod result_group;
pub use group::{emit as emit_group, select_payload_group};
pub use result_group::{emit as emit_result_group, select_result_group};
mod nested;
mod tagged;
pub use functional::{compile_live_aeneas, emit_mixed_products};
pub use nested::compile_nested_reads;
pub use tagged::{compile_tagged_maps, compile_tagged_pairs, compile_tagged_reads};

#[cfg(test)]
mod tests;
use backend_js::payloads::{
    self,
    live::{Observation, Views},
};

pub struct LiveUnit {
    unit: Unit,
    plan: Plan,
}

pub fn compile_live(input: &[u8], manifest: &[u8]) -> Result<LiveUnit> {
    let mut plan = Plan::default();
    let unit = compile_using(input, manifest, Some(&mut plan))?;
    Ok(LiveUnit { unit, plan })
}

/// An independent public boundary for by-value or readonly nominal records.
/// A direct by-value move keeps the caller's already checked object.
/// Borrowed identities, writable aliases, sums and tuples cannot escape.
pub fn compile_live_products(input: &[u8], manifest: &[u8]) -> Result<LiveUnit> {
    let mut plan = Plan {
        products: true,
        ..Plan::default()
    };
    let unit = compile_using(input, manifest, Some(&mut plan))?;
    if plan.roots.is_empty() && plan.transfers.is_empty() {
        return Err("live products require a public record argument".into());
    }
    Ok(LiveUnit { unit, plan })
}

impl LiveUnit {
    pub fn check_owned_results(&self) -> Result<()> {
        self.unit.check_owned_results()
    }

    pub fn declarations(&self) -> Result<String> {
        self.unit.declarations()
    }

    pub(in crate::compilation) fn section_declarations(&self) -> Result<String> {
        self.unit.named_declarations(if self.plan.products {
            "$Product"
        } else {
            "$Payload"
        })
    }

    fn views(&self) -> Views<'_> {
        Views {
            roots: &self.plan.roots,
            transfers: &self.plan.transfers,
            operations: &self.plan.effects,
        }
    }

    pub(in crate::compilation) fn append(
        &self,
        module: backend_js::ClosedModule,
    ) -> Result<backend_js::ClosedModule> {
        if self.plan.products {
            module.with_products(&self.unit.core, self.views())
        } else {
            module.with_payloads(&self.unit.core, &self.unit.sums, self.views())
        }
        .map_err(|e| e.to_string())
    }

    pub fn emit(&self) -> Result<String> {
        let views = self.views();
        let module = if self.plan.products {
            payloads::lower_live_products(&self.unit.core, views)
        } else {
            payloads::lower_live(&self.unit.core, &self.unit.sums, views)
        }
        .map_err(|e| e.to_string())?;
        Ok(module.source().to_owned())
    }
}

#[derive(Default)]
pub(super) struct Plan {
    pub(super) products: bool,
    offset: usize,
    roots: BTreeMap<usize, c::FunctionId>,
    transfers: BTreeSet<usize>,
    // One specialization per original function. A mixed call containing
    // owned and borrowed records must still satisfy the exact Core signature.
    queue: Vec<usize>,
    effects: Vec<Observation>,
}

// Check the source move as well as the independently validated owned Core
// return. A projection, a loan or a fresh aggregate never gets this role.
fn direct_move(d: &l::Declaration) -> bool {
    let ty = &d.signature["output"];
    let body = &d.body["Structured"];
    let Some([live, assign, dead, ret]) = body["body"]["statements"].as_array().map(Vec::as_slice)
    else {
        return false;
    };
    let place = |index: usize| json!({"kind":{"Local":index},"ty":ty});
    ty["Untagged"].get("Adt").is_some()
        && d.signature["inputs"] == json!([ty])
        && body["bound_body_regions"] == 0
        && body["locals"]["locals"]
            .as_array()
            .is_some_and(|v| v.len() == 2)
        && live["kind"] == json!({"StorageLive":0})
        && assign["kind"] == json!({"Assign":[place(0),{"Use":[{"Move":place(1)},"Yes"]}]})
        && dead["kind"] == json!({"StorageDead":1})
        && ret["kind"] == "Return"
}

impl Plan {
    pub(super) fn exported(&self, function: c::FunctionId) -> bool {
        self.roots.contains_key(&function.0)
    }

    pub(super) fn register(&mut self, function: c::FunctionId) -> Result<c::FunctionId> {
        if function.0 >= self.offset {
            return Err("unknown live payload target".into());
        }
        let index = self
            .queue
            .iter()
            .position(|f| *f == function.0)
            .unwrap_or_else(|| {
                self.queue.push(function.0);
                self.queue.len() - 1
            });
        if self.queue.len() > 128 {
            return Err("live payload function budget".into());
        }
        Ok(c::FunctionId(self.offset + index))
    }

    pub(super) fn operation(&mut self, op: Observation, arguments: Vec<Id>) -> Op {
        let index = self
            .effects
            .iter()
            .position(|v| *v == op)
            .unwrap_or_else(|| {
                self.effects.push(op);
                self.effects.len() - 1
            });
        Op::HostCall {
            capability: c::HostCapabilityId(index),
            arguments,
        }
    }

    pub(super) fn extend(
        &mut self,
        ctx: &mut Context,
        functions: &mut Vec<c::Function>,
        exports: &[c::Export],
    ) -> Result<Vec<c::HostCapability>> {
        self.offset = functions.len();
        let original_layouts = ctx.records.len();
        let original_queue = ctx.queue.len();
        for export in exports {
            let root = export.function;
            if functions[root.0]
                .parameters
                .iter()
                .any(|ty| matches!(ty, Type::Record(_)))
            {
                if self.products
                    && let Some(&Work::Source(id)) = ctx.queue.get(root.0)
                    && direct_move(ctx.function(id)?)
                {
                    self.transfers.insert(root.0);
                    continue;
                }
                let private = self.register(root)?;
                self.roots.insert(root.0, private);
            }
        }
        while let Some(&original) = self.queue.get(functions.len() - self.offset) {
            let Some(&Work::Source(id)) = ctx.queue.get(original) else {
                return Err("live payload requires a source function".into());
            };
            let declaration = ctx.function(id)?;
            let f = flow::lower(ctx, declaration, Some(self))
                .map_err(|e| format!("live payload function {id}: {e}"))?;
            if ctx.records.len() != original_layouts || ctx.queue.len() != original_queue {
                return Err("live payload specialization changed source admission".into());
            }
            functions.push(f);
        }
        self.effects
            .iter()
            .enumerate()
            .map(|(i, op)| {
                op.contract(i, &ctx.records, &ctx.sums)
                    .map_err(|e| e.to_string())
            })
            .collect()
    }
}

// Keep this fixture outside the tagged payload test filter. It uses
// independent Charon documents with no payload tags.
#[test]
#[ignore = "requires the live product fixture"]
fn product_observations_bind_each_receiver_and_field() {
    use tests::{Answer::*, run, word};
    let source = std::fs::read(std::env::var_os("LLBC_LIVE_PRODUCT").unwrap()).unwrap();
    let manifest=serde_json::to_vec(&json!({
        "roots":["first","sum","nested","borrowed"],
        "exports":[{"name":"first","function":0},{"name":"sum","function":1},{"name":"nested","function":2},{"name":"borrowed","function":3}],
        "boundary":"checked_rust_scalars"
    })).unwrap();
    let mut view = compile_live_products(&source, &manifest).unwrap();
    assert_eq!(run(&view, 0, vec![(1, "first", Number(17))]), Ok(word(17)));
    assert_eq!(run(&view, 3, vec![(1, "first", Number(19))]), Ok(word(19)));
    assert_eq!(
        run(
            &view,
            1,
            vec![(1, "first", Number(2)), (1, "second", Number(5))]
        ),
        Ok(word(7))
    );
    assert_eq!(
        run(
            &view,
            2,
            vec![
                (1, "first", Record(8)),
                (8, "first", Number(2)),
                (1, "second", Record(9)),
                (9, "first", Number(11))
            ]
        ),
        Ok(word(13))
    );
    assert!(
        matches!(run(&view,2,vec![(1,"first",Record(8)),(8,"first",Number(2)),
        (1,"second",Fail)]),Err(c::ExecutionError::HostFailure{error,..}) if error.message=="original")
    );
    assert!(matches!(
        run(&view, 0, vec![(1, "first", Flag(true))]),
        Err(c::ExecutionError::HostResultShape(_))
    ));
    assert!(view.unit.emit().is_err());
    view.emit().unwrap();
    let i = view
        .plan
        .effects
        .iter()
        .position(|op| {
            matches!(op,
        Observation::Field{parent,variant:None,index:0}
        if view.unit.core.records()[parent.0].fields[0].name=="x")
        })
        .unwrap();
    let original = view.plan.effects[i];
    let Observation::Field { index, .. } = &mut view.plan.effects[i] else {
        unreachable!()
    };
    *index = 1;
    assert!(view.emit().is_err());
    view.plan.effects[i] = original;
    view.emit().unwrap();
    view.plan.roots.remove(&0);
    assert!(view.emit().is_err());

    let manifest = serde_json::to_vec(&json!({
        "roots":["transfer","fresh"],
        "exports":[{"name":"transfer","function":0},{"name":"fresh","function":1}],
        "boundary":"checked_rust_scalars"
    }))
    .unwrap();
    let mut mixed = compile_live_products(&source, &manifest).unwrap();
    let input = json!({"x": 17, "y": 3});
    assert_eq!(
        mixed
            .unit
            .observe("transfer", std::slice::from_ref(&input))
            .unwrap(),
        Some(input)
    );
    assert_eq!(mixed.plan.transfers, BTreeSet::from([0]));
    mixed.emit().unwrap();
    mixed.plan.transfers.clear();
    assert!(mixed.emit().is_err());
    mixed.plan.transfers.insert(0);
    mixed.plan.transfers.insert(999);
    assert!(mixed.emit().is_err());
    mixed.plan.transfers.remove(&999);
    mixed.plan.transfers.insert(1);
    mixed.plan.roots.remove(&1);
    // Same nominal signature, but the body reads and constructs a new value.
    assert!(mixed.emit().is_err());
}

#[test]
fn live_functional_branches_use_the_guarded_receiver() {
    use tests::{Answer::*, run};
    let source = json!({
        "version":1, "records":[{"name":"Probe.Flags","fields":[
            {"name":"a","ty":"bool"},{"name":"b","ty":"bool"}]}],
        "functions":[{"name":"Probe.both","parameters":[{"record":0}],"result":"bool",
          "body":["branch",["field",0,0,["param",0]],["ret",["field",0,1,["param",0]]],
                  ["ret",["boolean",false]]]}]
    });
    let manifest = json!({"roots":["Probe.both"],"exports":[{"name":"test","function":0}],
                          "boundary":"checked_rust_scalars"});
    let view = |doc: &Value| {
        compile_live_aeneas(doc.to_string().as_bytes(), manifest.to_string().as_bytes())
    };
    let mut live = view(&source).unwrap();
    assert_eq!(
        run(&live, 0, vec![(1, "first", Flag(false))]),
        Ok(c::Value::Bool(false))
    );
    for b in [true, false] {
        assert_eq!(
            run(
                &live,
                0,
                vec![(1, "first", Flag(true)), (1, "second", Flag(b))]
            ),
            Ok(c::Value::Bool(b))
        );
    }
    for steps in [
        vec![(1, "first", Fail)],
        vec![(1, "first", Flag(true)), (1, "second", Fail)],
    ] {
        assert!(
            matches!(run(&live,0,steps),Err(c::ExecutionError::HostFailure { error, .. }) if error.message == "original")
        );
    }
    live.emit().unwrap();
    live.plan.effects.swap(0, 1);
    assert!(live.emit().is_err());
    live.plan.effects.swap(0, 1);
    live.plan.roots.insert(0, c::FunctionId(0));
    assert!(live.emit().is_err());
    let mut literal_guard = source.clone();
    literal_guard["functions"][0]["body"][1] = json!(["boolean", true]);
    assert!(view(&literal_guard).is_err());
    let mut identity = source.clone();
    identity["functions"][0]["result"] = json!({"record":0});
    identity["functions"][0]["body"] = json!(["ret", ["param", 0]]);
    assert!(view(&identity).is_err());
    let mut direct = source.clone();
    direct["functions"][0]["body"] = json!(["ret", ["field", 0, 1, ["param", 0]]]);
    assert_eq!(
        run(&view(&direct).unwrap(), 0, vec![(1, "second", Flag(true))]),
        Ok(c::Value::Bool(true))
    );
}

#[test]
fn signed_fields_require_the_matching_layout_and_a_live_projection() {
    use tests::{Answer::*, run};
    let doc = json!({
        "version":1,
        "records":[{"name":"Probe.Point","fields":[
            {"name":"x","ty":"i32"},{"name":"y","ty":"i32"}]}],
        "functions":[{"name":"Probe.get","parameters":[{"record":0}],"result":"i32",
          "body":["ret",["field",0,1,["param",0]]]}]
    });
    let manifest = json!({"roots":["Probe.get"],"exports":[{"name":"get","function":0}],
                         "boundary":"checked_rust_scalars"})
    .to_string();
    let view = |doc: &Value| compile_live_aeneas(doc.to_string().as_bytes(), manifest.as_bytes());
    assert!(
        crate::compilation::compile("aeneas", doc.to_string().as_bytes(), manifest.as_bytes())
            .is_err()
    );
    let live = view(&doc).unwrap();
    for x in [i32::MIN, -1, 0, i32::MAX] {
        assert_eq!(
            run(&live, 0, vec![(1, "second", Signed(x))]),
            Ok(c::Value::I32(x))
        );
    }
    assert!(matches!(run(&live,0,vec![(1,"second",Fail)]),
        Err(c::ExecutionError::HostFailure { error, .. }) if error.message=="original"));
    for (path, changed) in [
        ("/records/0/fields/1/ty", json!("u32")),
        ("/functions/0/body/1/1", json!(1)),
        ("/functions/0/body/1/2", json!(2)),
        ("/functions/0/result", json!("u32")),
        ("/functions/0/parameters/0", json!("i32")),
        ("/functions/0/body", json!(["ret", ["literal", 1]])),
        ("/version", json!(2)),
    ] {
        let mut altered = doc.clone();
        *altered.pointer_mut(path).unwrap() = changed;
        assert!(view(&altered).is_err(), "{path}");
    }
    for key in ["hosts", "source_target", "enums"] {
        let mut altered = doc.clone();
        altered[key] = json!([]);
        assert!(view(&altered).is_err(), "{key}");
    }
}
