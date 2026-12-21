//! Monomorphisation of local generic functions and static trait dispatch.
//!
//! The pass rewrites Charon LLBC before the default emitter sees it, so the
//! emitter only ever decodes monomorphic bodies. Aeneas extracts the same
//! generic LLBC, where a trait bound becomes an instance argument; an
//! instance here is that function applied to one concrete argument. See
//! `emitter/GENERICS.md`.
//!
//! Every call whose callee is a local generic function, or a trait method whose
//! trait reference resolves to an impl, becomes a direct call to a fresh
//! declaration. The fresh declaration is the callee with its type parameters and
//! trait clauses substituted, and it is processed in turn. Generic originals are
//! then dropped, because they have no JS form of their own.

use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Result<T> = std::result::Result<T, String>;

/// Polymorphic recursion would otherwise instantiate forever.
const INSTANCE_LIMIT: usize = 512;

const GENERIC_KEYS: [&str; 3] = ["types", "const_generics", "trait_clauses"];

type Id = usize;

pub(super) fn generic(decl: &Value) -> bool {
    GENERIC_KEYS.iter().any(|key| {
        decl["generics"][*key]
            .as_array()
            .is_some_and(|args| !args.is_empty())
    })
}

pub(super) fn local(decl: &Value) -> bool {
    decl["item_meta"]["is_local"] == true && decl["item_meta"]["is_extern"] == false
}

fn name(decl: &Value) -> String {
    decl["item_meta"]["name"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|part| part["Ident"][0].as_str())
        .collect::<Vec<_>>()
        .join("::")
}

/// Concrete arguments for one binder level: `types[i]` replaces type variable
/// `i`, and `trait_refs[i]` replaces trait clause `i`.
#[derive(Clone, Default)]
pub(super) struct Arguments {
    types: Vec<Value>,
    trait_refs: Vec<Value>,
}

impl Arguments {
    pub(super) fn from_value(generics: &Value) -> Result<Self> {
        if generics
            .get("const_generics")
            .and_then(Value::as_array)
            .is_some_and(|args| !args.is_empty())
        {
            return Err("const generics are outside the subset".into());
        }
        let list = |key: &str| {
            generics
                .get(key)
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default()
        };
        let trait_refs = list("trait_refs")
            .into_iter()
            .map(|binder| {
                binder
                    .get("skip_binder")
                    .cloned()
                    .ok_or_else(|| "malformed trait reference".to_owned())
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            types: list("types"),
            trait_refs,
        })
    }

    fn is_empty(&self) -> bool {
        self.types.is_empty() && self.trait_refs.is_empty()
    }
}

/// `{"Free": i}` or `{"Bound": [0, i]}`; other de Bruijn levels belong to
/// binders nested inside the value and are left alone.
fn variable(var: &Value, bound: bool) -> Option<usize> {
    let index = if bound {
        let [level, index] = var.get("Bound")?.as_array()?.as_slice() else {
            return None;
        };
        (level.as_u64()? == 0).then_some(index)?
    } else {
        var.get("Free")?
    };
    usize::try_from(index.as_u64()?).ok()
}

/// Replace type variables and trait clauses of one binder level.
pub(super) fn substitute(value: &Value, args: &Arguments, bound: bool) -> Result<Value> {
    match value {
        Value::Object(fields) => {
            if let Some(Value::Object(inner)) = fields.get("Untagged")
                && fields.len() == 1
            {
                if let Some(var) = inner.get("TypeVar")
                    && let Some(index) = variable(var, bound)
                {
                    return args
                        .types
                        .get(index)
                        .cloned()
                        .ok_or_else(|| format!("type variable {index} has no argument"));
                }
                if let Some(Value::Array(clause)) =
                    inner.get("kind").and_then(|kind| kind.get("Clause"))
                    && let Some(index) = clause.first().and_then(|var| variable(var, bound))
                {
                    return args
                        .trait_refs
                        .get(index)
                        .cloned()
                        .ok_or_else(|| format!("trait clause {index} has no argument"));
                }
            }
            if let Some(var) = fields.get("Var")
                && fields.len() == 1
                && variable(var, bound).is_some()
            {
                // A region or const generic variable. Regions have no JS
                // meaning and const generics were refused when the arguments
                // were built, so erase it.
                return Ok(json!("Erased"));
            }
            fields
                .iter()
                .map(|(key, value)| Ok((key.clone(), substitute(value, args, bound)?)))
                .collect::<Result<Map<_, _>>>()
                .map(Value::Object)
        }
        Value::Array(items) => items
            .iter()
            .map(|item| substitute(item, args, bound))
            .collect::<Result<_>>()
            .map(Value::Array),
        _ => Ok(value.clone()),
    }
}

/// Instance keys ignore regions: lifetimes never change emitted code.
fn erase_regions(value: &Value) -> Value {
    match value {
        Value::Object(fields) => Value::Object(
            fields
                .iter()
                .filter(|(key, _)| !matches!(key.as_str(), "regions" | "outlives"))
                .map(|(key, value)| (key.clone(), erase_regions(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(erase_regions).collect()),
        _ => value.clone(),
    }
}

pub(super) fn mentions(value: &Value, tag: &str) -> bool {
    match value {
        Value::Object(fields) => fields
            .iter()
            .any(|(key, value)| key == tag || mentions(value, tag)),
        Value::Array(items) => items.iter().any(|item| mentions(item, tag)),
        _ => false,
    }
}

pub(super) fn empty_generics() -> Value {
    json!({ "regions": [], "types": [], "const_generics": [], "trait_refs": [] })
}

struct Pass {
    decls: BTreeMap<Id, Value>,
    impls: BTreeMap<Id, Value>,
    instances: BTreeMap<String, Id>,
    pending: VecDeque<Id>,
    next_id: Id,
}

impl Pass {
    fn trait_impl(&self, id: Id) -> Result<&Value> {
        self.impls
            .get(&id)
            .ok_or_else(|| format!("missing trait implementation {id}"))
    }

    /// Reduce a resolved trait reference to `TraitImpl`. A supertrait
    /// reference names the parent impl through the child impl.
    fn normalise(&self, reference: &Value) -> Result<Value> {
        let inner = reference
            .get("Untagged")
            .ok_or("malformed trait reference")?;
        let kind = inner.get("kind").ok_or("malformed trait reference")?;
        if kind.get("TraitImpl").is_some() {
            return Ok(reference.clone());
        }
        if let Some(Value::Array(parent)) = kind.get("ParentClause")
            && let [child, index, ..] = parent.as_slice()
            && let Some(index) = index.as_u64().and_then(|i| usize::try_from(i).ok())
        {
            let child = self.normalise(child)?;
            let (implementation, args) = self.impl_arguments(&child)?;
            let implied = implementation
                .get("implied_trait_refs")
                .and_then(|refs| refs.get(index))
                .and_then(|binder| binder.get("skip_binder"))
                .ok_or("missing supertrait implementation")?;
            return self.normalise(&substitute(implied, &args, false)?);
        }
        if kind.get("Clause").is_some() {
            return Err("trait method call has no concrete implementation".into());
        }
        Err("only trait implementations from source impls are supported".into())
    }

    fn impl_arguments(&self, reference: &Value) -> Result<(&Value, Arguments)> {
        let target = &reference["Untagged"]["kind"]["TraitImpl"];
        let id = target
            .get("id")
            .and_then(Value::as_u64)
            .and_then(|id| Id::try_from(id).ok())
            .ok_or("malformed trait implementation reference")?;
        let implementation = self.trait_impl(id)?;
        let args = Arguments::from_value(target.get("generics").unwrap_or(&Value::Null))?;
        Ok((implementation, args))
    }

    /// Resolve `trait_ref.method` to the impl's function and its arguments.
    fn trait_method(&self, reference: &Value, method: &Value, call: &Value) -> Result<(Id, Value)> {
        let reference = self.normalise(reference)?;
        let (implementation, impl_args) = self.impl_arguments(&reference)?;
        let entry = implementation
            .get("methods")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .find(|entry| {
                entry
                    .get("skip_binder")
                    .and_then(|body| body.get("kind"))
                    .and_then(|kind| kind.get("TraitMethod"))
                    .and_then(|path| path.get(1))
                    == Some(method)
            })
            .and_then(|entry| entry.get("skip_binder"))
            .or_else(|| {
                // Older layouts keep the method kind beside the binder.
                implementation
                    .get("methods")
                    .and_then(Value::as_array)
                    .into_iter()
                    .flatten()
                    .find(|entry| {
                        entry
                            .get("kind")
                            .and_then(|kind| kind.get("TraitMethod"))
                            .and_then(|path| path.get(1))
                            == Some(method)
                    })
                    .and_then(|entry| entry.get("skip_binder"))
            })
            .ok_or("trait implementation lacks the called method")?;
        let id = entry
            .get("id")
            .and_then(Value::as_u64)
            .and_then(|id| Id::try_from(id).ok())
            .ok_or("malformed trait method")?;
        let generics = entry.get("generics").ok_or("malformed trait method")?;
        // Impl parameters are free in the method reference; the method's own
        // parameters are bound and come from the call site.
        let generics = substitute(generics, &impl_args, false)?;
        let generics = substitute(&generics, &Arguments::from_value(call)?, true)?;
        Ok((id, generics))
    }

    /// Point a call at a monomorphic declaration.
    fn resolve(&mut self, function: &mut Map<String, Value>) -> Result<()> {
        let kind = function.get("kind").cloned().unwrap_or(Value::Null);
        let generics = function.get("generics").cloned().unwrap_or(Value::Null);
        let (id, generics) = if let Some(Value::Array(method)) = kind.get("Trait") {
            let [reference, method] = method.as_slice() else {
                return Err("malformed trait method call".into());
            };
            self.trait_method(reference, method, &generics)?
        } else if let Some(id) = kind.get("Fun").and_then(Value::as_u64) {
            (Id::try_from(id).map_err(|_| "function id")?, generics)
        } else {
            return Ok(());
        };
        let args = Arguments::from_value(&generics)?;
        let Some(decl) = self.decls.get(&id) else {
            return Err(format!("missing function {id}"));
        };
        let target = if local(decl) && generic(decl) {
            if args.is_empty() {
                return Err(format!("{}: generic call has no arguments", name(decl)));
            }
            function.insert("generics".into(), empty_generics());
            self.instance(id, &generics, &args)?
        } else {
            // Monomorphic callees and non-local items keep their generics;
            // the emitter decides whether it knows them.
            function.insert("generics".into(), generics);
            id
        };
        function.insert("kind".into(), json!({ "Fun": target }));
        Ok(())
    }

    fn instance(&mut self, id: Id, generics: &Value, args: &Arguments) -> Result<Id> {
        let key = format!("{id}:{}", erase_regions(generics));
        if let Some(instance) = self.instances.get(&key) {
            return Ok(*instance);
        }
        if self.instances.len() == INSTANCE_LIMIT {
            return Err(format!(
                "more than {INSTANCE_LIMIT} generic instances (polymorphic recursion?)"
            ));
        }
        let decl = &self.decls[&id];
        if decl["generics"]["const_generics"]
            .as_array()
            .is_some_and(|args| !args.is_empty())
        {
            return Err(format!(
                "{}: const generics are outside the subset",
                name(decl)
            ));
        }
        let instance = self.next_id;
        self.next_id += 1;
        let mut copy = decl.clone();
        copy["def_id"] = json!(instance);
        copy["item_meta"]["attr_info"]["public"] = json!(false);
        copy["generics"] = json!({
            "regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "outlives": [], "trait_type_constraints": []
        });
        copy["signature"] = substitute(&decl["signature"], args, false)?;
        copy["body"] = substitute(&decl["body"], args, false)
            .map_err(|err| format!("{}: {err}", name(decl)))?;
        self.decls.insert(instance, copy);
        self.instances.insert(key, instance);
        self.pending.push_back(instance);
        Ok(instance)
    }

    /// In an instance every call must resolve. A source function that was
    /// already monomorphic keeps an unresolvable call unchanged, so the
    /// emitter reports it, or skips the function, exactly as before.
    fn rewrite_calls(&mut self, node: &mut Value, instance: bool) -> Result<()> {
        match node {
            Value::Object(fields) => {
                if let Some(Value::Object(function)) = fields
                    .get_mut("func")
                    .and_then(|func| func.get_mut("Regular"))
                {
                    let original = function.clone();
                    if let Err(err) = self.resolve(function) {
                        // A local generic callee is dropped below, so its call
                        // must always resolve.
                        let generic_callee = original["kind"]["Fun"]
                            .as_u64()
                            .and_then(|id| self.decls.get(&Id::try_from(id).ok()?))
                            .is_some_and(|decl| local(decl) && generic(decl));
                        if instance || generic_callee {
                            return Err(err);
                        }
                        *function = original;
                    }
                }
                for value in fields.values_mut() {
                    self.rewrite_calls(value, instance)?;
                }
            }
            Value::Array(items) => {
                for item in items {
                    self.rewrite_calls(item, instance)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn process(&mut self, id: Id, instance: bool) -> Result<()> {
        let decl = &self.decls[&id];
        if mentions(&decl["signature"], "DynTrait") || mentions(&decl["body"], "DynTrait") {
            return Err(format!("{}: dyn Trait is outside the subset", name(decl)));
        }
        let mut body = self.decls.get_mut(&id).expect("queued")["body"].take();
        let result = self.rewrite_calls(&mut body, instance);
        let decl = self.decls.get_mut(&id).expect("queued");
        decl["body"] = body;
        result.map_err(|err| format!("{}: {err}", name(decl)))
    }
}

/// Monomorphise `translated` (Charon's `translated` object) in place.
pub fn run(translated: &mut Value) -> Result<()> {
    let id = |value: &Value| {
        value["def_id"]
            .as_u64()
            .and_then(|id| Id::try_from(id).ok())
    };
    let decls: BTreeMap<Id, Value> = translated["fun_decls"]
        .as_array_mut()
        .map(std::mem::take)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|decl| Some((id(&decl)?, decl)))
        .collect();
    // `#[derive(Debug)]` (and hand-written `Display`/`Debug`) impls take a
    // `&mut Formatter`, whose internals are `dyn Write`. Nothing in the subset
    // can call them, so drop their methods rather than refuse the crate.
    let formatting: BTreeSet<u64> = translated["trait_decls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|decl| {
            let path = name(decl);
            path == "core::fmt::Debug" || path == "core::fmt::Display"
        })
        .filter_map(|decl| decl["def_id"].as_u64())
        .collect();
    let mut decls = decls;
    decls.retain(|_, decl| {
        !(local(decl)
            && decl["src"]["TraitImpl"]["trait_ref"]["id"]
                .as_u64()
                .is_some_and(|trait_id| formatting.contains(&trait_id)))
    });
    let impls = translated["trait_impls"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|implementation| Some((id(implementation)?, implementation.clone())))
        .collect();
    if let Some(decl) = decls.values().find(|d| {
        local(d)
            && generic(d)
            && d["item_meta"]["attr_info"]["public"] == true
            && d["src"] == "Normal"
    }) {
        return Err(format!(
            "{}: public generic functions cannot be exported; export a monomorphic wrapper",
            name(decl)
        ));
    }
    let roots = decls
        .iter()
        .filter(|(_, d)| local(d) && !generic(d))
        .map(|(id, _)| *id)
        .collect();
    let next_id = decls.keys().next_back().map_or(0, |id| id + 1);
    let mut pass = Pass {
        decls,
        impls,
        instances: BTreeMap::new(),
        pending: roots,
        next_id,
    };
    while let Some(id) = pass.pending.pop_front() {
        pass.process(id, id >= next_id)?;
    }
    let mut decls: Vec<Value> = pass
        .decls
        .into_values()
        .filter(|decl| !(local(decl) && generic(decl)))
        .collect();
    let mut types = Types::new(translated);
    for decl in &mut decls {
        if local(decl) {
            types.rewrite(&mut decl["signature"])?;
            types.rewrite(&mut decl["body"])?;
        }
    }
    types.finish(translated)?;
    // Charon indexes `fun_decls` by id; dropped generic originals become null.
    let mut slots = vec![Value::Null; pass.next_id];
    for decl in decls {
        let id = id(&decl).expect("indexed");
        slots[id] = decl;
    }
    translated["fun_decls"] = Value::Array(slots);
    Ok(())
}

/// Monomorphic copies of local generic structs, one per argument list.
struct Types {
    decls: BTreeMap<Id, Value>,
    instances: BTreeMap<String, Id>,
    pending: Vec<Id>,
    next_id: Id,
}

impl Types {
    fn new(translated: &mut Value) -> Self {
        let decls: BTreeMap<Id, Value> = translated["type_decls"]
            .as_array_mut()
            .map(std::mem::take)
            .unwrap_or_default()
            .into_iter()
            .filter_map(|decl| Some((Id::try_from(decl["def_id"].as_u64()?).ok()?, decl)))
            .collect();
        let next_id = decls.keys().next_back().map_or(0, |id| id + 1);
        Self {
            decls,
            instances: BTreeMap::new(),
            pending: Vec::new(),
            next_id,
        }
    }

    /// Replace each reference to a local generic struct with its instance.
    fn rewrite(&mut self, node: &mut Value) -> Result<()> {
        match node {
            Value::Object(fields) => {
                if fields.len() == 3
                    && fields.get("builtin") == Some(&Value::Null)
                    && let Some(id) = fields
                        .get("id")
                        .and_then(Value::as_u64)
                        .and_then(|id| Id::try_from(id).ok())
                    && let Some(decl) = self.decls.get(&id)
                    && local(decl)
                    && generic(decl)
                {
                    let generics = fields.get("generics").cloned().unwrap_or(Value::Null);
                    let instance = self.instance(id, &generics)?;
                    fields.insert("id".into(), json!(instance));
                    fields.insert("generics".into(), empty_generics());
                    return Ok(());
                }
                for value in fields.values_mut() {
                    self.rewrite(value)?;
                }
            }
            Value::Array(items) => {
                for item in items {
                    self.rewrite(item)?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn instance(&mut self, id: Id, generics: &Value) -> Result<Id> {
        let key = format!("{id}:{}", erase_regions(generics));
        if let Some(instance) = self.instances.get(&key) {
            return Ok(*instance);
        }
        if self.instances.len() == INSTANCE_LIMIT {
            return Err(format!(
                "more than {INSTANCE_LIMIT} generic struct instances"
            ));
        }
        let decl = &self.decls[&id];
        let args =
            Arguments::from_value(generics).map_err(|err| format!("{}: {err}", name(decl)))?;
        if decl["generics"]["const_generics"]
            .as_array()
            .is_some_and(|args| !args.is_empty())
        {
            return Err(format!(
                "{}: const generics are outside the subset",
                name(decl)
            ));
        }
        let instance = self.next_id;
        self.next_id += 1;
        let mut copy = decl.clone();
        copy["def_id"] = json!(instance);
        copy["generics"] = json!({
            "regions": [], "types": [], "const_generics": [], "trait_clauses": [],
            "outlives": [], "trait_type_constraints": []
        });
        copy["kind"] = substitute(&decl["kind"], &args, false)?;
        self.decls.insert(instance, copy);
        self.instances.insert(key, instance);
        self.pending.push(instance);
        Ok(instance)
    }

    fn finish(mut self, translated: &mut Value) -> Result<()> {
        // Field types of an instance can name further generic structs.
        while let Some(id) = self.pending.pop() {
            let mut kind = self.decls.get_mut(&id).expect("queued")["kind"].take();
            let result = self.rewrite(&mut kind);
            self.decls.get_mut(&id).expect("queued")["kind"] = kind;
            result?;
        }
        let mut slots = vec![Value::Null; self.next_id];
        for (id, decl) in self.decls {
            slots[id] = decl;
        }
        translated["type_decls"] = Value::Array(slots);
        Ok(())
    }
}
