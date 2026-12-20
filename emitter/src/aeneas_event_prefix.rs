//! Join the original functional event prefix to the shared live dispatcher.
use crate::sha256_hex;
use crate::{
    aeneas_drain::{
        LayoutTables,
        layout::{Compare, Owned, Shape},
    },
    compilation::aeneas_live::Registry,
    external_core::lower_dispatch,
    llbc as l,
    scalar_core::dispatch_prefix::direct_arms,
};
use core_ir as c;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

const SOURCE: &str = "Aeneas event dispatch differs from the original checked source roles";

pub struct DispatchArtifacts<'a> {
    pub witness: &'a [u8],
    pub lean: &'a [u8],
    pub lean_object: &'a [u8],
    pub llbc: &'a [u8],
}

/// Exact bytes obtained independently from the trusted Lean driver. Passing a
/// user artifact twice does not authenticate its source evidence.
pub struct FunctionalReplay<'a> {
    pub witness: &'a [u8],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Stamp {
    sha256: String,
    bytes: usize,
}

impl Stamp {
    fn matches(&self, data: &[u8]) -> bool {
        self.bytes == data.len() && self.sha256 == sha256_hex(data)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Stamps {
    lean: Stamp,
    lean_object: Stamp,
    llbc: Stamp,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    format: String,
    root: String,
    app: Shape,
    event: Shape,
    #[serde(rename = "enum")]
    action: Shape,
    arms: Vec<Arm>,
    artifacts: Stamps,
}

/// A selected source role. A direct Boolean literal is supplied by the arm's
/// separately checked adapter. An inline schedule has its own checked body.
#[derive(Debug, PartialEq, Eq, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Role {
    Direct {
        callee: String,
        literal: Option<bool>,
    },
    Inline {
        calls: Vec<String>,
    },
}

#[derive(Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Arm {
    pub tag: u32,
    pub constructor: String,
    pub role: Role,
}

fn path(meta: &l::ItemMeta) -> Option<Vec<&str>> {
    meta.name.iter().map(l::PathPart::ident).collect()
}

fn matches_nominal(meta: &l::ItemMeta, name: &str, rust_root: &str) -> bool {
    let Some((_, tail)) = name.split_once('.') else {
        return false;
    };
    let Some(parts) = path(meta) else {
        return false;
    };
    let source = match parts.as_slice() {
        [root, rest @ ..] if *root == rust_root => rest,
        _ => &parts,
    };
    source.iter().copied().eq(tail.split('.'))
}

fn checked_nominal(
    source: &l::Source,
    id: l::Id,
    name: &str,
    rust_root: &str,
) -> Result<(), String> {
    let mut selected = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|decl| decl.def_id == id);
    let decl = selected.next().ok_or(SOURCE)?;
    if selected.next().is_some()
        || !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || !matches_nominal(&decl.item_meta, name, rust_root)
    {
        return Err(SOURCE.into());
    }
    Ok(())
}

fn check_source(witness: &Witness, source: &l::Source) -> Result<l::Id, String> {
    let Shape::Record { nominal: app, .. } = &witness.app else {
        return Err(SOURCE.into());
    };
    let Shape::Record {
        nominal: event,
        fields,
    } = &witness.event
    else {
        return Err(SOURCE.into());
    };
    let [raw] = fields.as_slice() else {
        return Err(SOURCE.into());
    };
    let Shape::Enum {
        nominal: action,
        discriminants,
    } = &witness.action
    else {
        return Err(SOURCE.into());
    };
    if !matches!(raw.kind, Shape::U32)
        || witness.arms.is_empty()
        || !witness
            .arms
            .iter()
            .map(|arm| arm.tag)
            .eq(discriminants.iter().copied())
        || discriminants.iter().copied().collect::<BTreeSet<_>>().len() != discriminants.len()
    {
        return Err(SOURCE.into());
    }
    let declarations = source.translated.fun_decls.iter().flatten();
    let graph = declarations
        .clone()
        .map(|decl| (decl.def_id, decl))
        .collect::<BTreeMap<_, _>>();
    if graph.len() != declarations.count() {
        return Err(SOURCE.into());
    }
    let mut roots = graph.values().filter_map(|candidate| {
        let parts = path(&candidate.item_meta)?;
        let rust_root = *parts.first()?;
        matches_nominal(&candidate.item_meta, &witness.root, rust_root)
            .then_some((*candidate, rust_root))
    });
    let (root, rust_root) = roots.next().ok_or(SOURCE)?;
    if roots.next().is_some() || source.translated.pointer_width()? != c::PointerWidth::Bits64 {
        return Err(SOURCE.into());
    }
    let dispatch = direct_arms::check(source, root)?;
    let prefix = &dispatch.prefix;
    checked_nominal(source, prefix.record, app, rust_root)?;
    checked_nominal(source, prefix.event_nominal, event, rust_root)?;
    checked_nominal(source, prefix.action_nominal, action, rust_root)?;
    if prefix.event_field != 0 || prefix.arms.len() != witness.arms.len() {
        return Err(SOURCE.into());
    }
    let enum_decl = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|decl| decl.def_id == prefix.action_nominal)
        .ok_or(SOURCE)?;
    let variants = enum_decl.kind["Enum"].as_array().ok_or(SOURCE)?;
    if variants.len() != witness.arms.len() {
        return Err(SOURCE.into());
    }
    let switch = root.body["Structured"]["body"]["statements"]
        .as_array()
        .ok_or(SOURCE)?
        .iter()
        .find(|site| site["id"] == prefix.dispatch)
        .ok_or(SOURCE)?;
    let same_callee = |id: l::Id, name: &str| {
        graph
            .get(&id)
            .is_some_and(|decl| matches_nominal(&decl.item_meta, name, rust_root))
    };
    for (arm, variant) in witness.arms.iter().zip(variants) {
        let (owner, constructor) = arm.constructor.rsplit_once('.').ok_or(SOURCE)?;
        if owner != action
            || variant["name"] != constructor
            || variant["discriminant"]["Unsigned"][1]
                .as_str()
                .and_then(|tag| tag.parse().ok())
                != Some(arm.tag)
        {
            return Err(SOURCE.into());
        }
        let original = prefix
            .arms
            .iter()
            .find(|site| site.tag == arm.tag)
            .ok_or(SOURCE)?;
        match &arm.role {
            Role::Direct { callee, literal } => {
                let direct = dispatch.direct.get(&arm.tag).ok_or(SOURCE)?;
                if direct.literal != *literal || !same_callee(direct.declaration, callee) {
                    return Err(SOURCE.into());
                }
            }
            Role::Inline { calls } => {
                if calls.is_empty() || !dispatch.inline.contains(&arm.tag) {
                    return Err(SOURCE.into());
                }
                let rows = switch["kind"]["Switch"]["branches"][original.branch]["statements"]
                    .as_array()
                    .ok_or(SOURCE)?;
                let invoked = rows
                    .iter()
                    .filter_map(|row| row["kind"].get("Call"))
                    .map(|call| {
                        call["call"]["func"]["Regular"]["kind"]["Fun"]
                            .as_u64()
                            .and_then(|id| id.try_into().ok())
                            .ok_or(SOURCE)
                    })
                    .collect::<Result<Vec<l::Id>, _>>()?;
                if invoked.len() != calls.len()
                    || !invoked
                        .into_iter()
                        .zip(calls)
                        .all(|(id, name)| same_callee(id, name))
                {
                    return Err(SOURCE.into());
                }
            }
        }
    }
    Ok(root.def_id)
}

pub struct CheckedDispatch(Witness, l::Id);

/// Check exact functional source evidence and independently verify the Rust
/// prefix and arm identities. Inline positions alone never authorize effects.
pub fn prepare_dispatch(
    input: DispatchArtifacts<'_>,
    replay: FunctionalReplay<'_>,
) -> Result<CheckedDispatch, String> {
    if input.witness != replay.witness {
        return Err("Aeneas dispatch requires trusted functional replay".into());
    }
    let witness: Witness = serde_json::from_slice(input.witness).map_err(|err| err.to_string())?;
    if witness.format != "aeneas-live-dispatch-v1"
        || !witness.artifacts.lean.matches(input.lean)
        || !witness.artifacts.lean_object.matches(input.lean_object)
        || !witness.artifacts.llbc.matches(input.llbc)
    {
        return Err("Aeneas event source bytes differ from the checked witness".into());
    }
    let source: l::Source =
        serde_json::from_slice(input.llbc).map_err(|error| error.to_string())?;
    let root = check_source(&witness, &source)?;
    Ok(CheckedDispatch(witness, root))
}

/// Produced by separately checking the live arm for this entire source role.
/// `function` is the finalized `[RW App, Event] -> Unit` adapter.
pub struct BoundArm<'a> {
    pub(crate) source: &'a Arm,
    pub(crate) function: c::FunctionId,
}

impl CheckedDispatch {
    pub fn declaration(&self) -> &str {
        &self.0.root
    }
    pub fn arms(&self) -> &[Arm] {
        &self.0.arms
    }

    pub(crate) fn source_id(
        &self,
        files: crate::aeneas_drain::SourceFiles<'_>,
    ) -> Result<l::Id, String> {
        if !self.0.artifacts.lean.matches(files.lean)
            || !self.0.artifacts.lean_object.matches(files.lean_object)
            || !self.0.artifacts.llbc.matches(files.llbc)
        {
            return Err("Aeneas dispatch requires the same original source artifacts".into());
        }
        Ok(self.1)
    }

    pub(crate) fn event_layout(
        &self,
        files: crate::aeneas_drain::SourceFiles<'_>,
    ) -> Result<(&str, c::RecordLayout), String> {
        self.source_id(files)?;
        let Shape::Record { nominal, .. } = &self.0.event else {
            return Err(SOURCE.into());
        };
        let owned = Owned::new(&self.0.event)?;
        let [event] = owned.records.as_slice() else {
            return Err("Aeneas dispatcher requires one original Event layout".into());
        };
        if !owned.enums.is_empty()
            || event.fields.iter().any(|field| {
                !matches!(field.ty, c::Type::UInt(_) | c::Type::Bool | c::Type::String)
            })
        {
            return Err("Aeneas Event enrollment requires an independent scalar layout".into());
        }
        Ok((nominal, event.clone()))
    }

    /// Enroll the checked public dispatcher alongside the caller's private
    /// live arm functions. Mount and unmount can then use the same registry.
    pub fn append_to(
        &self,
        registry: &mut Registry<'_>,
        linked: &[BoundArm<'_>],
    ) -> Result<c::FunctionId, String> {
        let root = c::FunctionId(registry.program.functions.len());
        if registry.profile != c::PointerWidth::Bits64
            || registry.declarations.contains_key(self.declaration())
            || registry
                .targets
                .external
                .as_ref()
                .is_some_and(|abi| abi.roots.iter().any(|existing| existing.0 >= root.0))
        {
            return Err("Aeneas event root conflicts with the checked caller registry".into());
        }
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        let function = self.lower(&layouts, &registry.program.functions, root, linked)?;
        registry
            .targets
            .external
            .get_or_insert_with(|| c::ExternalAbi {
                roots: vec![],
                capabilities: vec![],
            })
            .roots
            .push(root);
        registry.program.functions.push(function);
        registry
            .declarations
            .insert(self.declaration().to_owned(), root);
        Ok(root)
    }

    pub(crate) fn resolve_layouts(
        &self,
        layouts: &LayoutTables<'_>,
    ) -> Result<(c::RecordId, c::RecordId), String> {
        let resolve = |shape: &Shape| {
            let Shape::Record { nominal, .. } = shape else {
                return Err(SOURCE);
            };
            let id = *layouts.record_ids.get(nominal).ok_or(SOURCE)?;
            if layouts
                .record_ids
                .values()
                .filter(|other| **other == id)
                .count()
                != 1
                || !shape.matches(
                    c::Type::Record(id),
                    &Compare {
                        records: layouts.records,
                        enums: layouts.enums,
                        nominal: Some(layouts),
                    },
                )
            {
                return Err(SOURCE);
            }
            Ok(id)
        };
        Ok((resolve(&self.0.app)?, resolve(&self.0.event)?))
    }

    /// Assemble only the pure selection CFG. The caller supplies checked live
    /// bodies and explicitly registers the resulting public root separately.
    pub fn lower(
        &self,
        layouts: &LayoutTables<'_>,
        functions: &[c::Function],
        root: c::FunctionId,
        linked: &[BoundArm<'_>],
    ) -> Result<c::Function, String> {
        let (app, event) = self.resolve_layouts(layouts)?;
        let input = c::Type::External(c::ExternalType::Record {
            record: app,
            access: c::RecordAccess::ReadWrite,
        });
        let mut by_tag = BTreeMap::new();
        let mut used = BTreeSet::new();
        for binding in linked {
            if binding.function == root
                || !used.insert(binding.function.0)
                || functions.get(binding.function.0).is_none_or(|callee| {
                    callee.parameters != [input, c::Type::Record(event)]
                        || callee.result != c::Type::Unit
                })
                || !self.arms().contains(binding.source)
                || by_tag.insert(binding.source.tag, binding).is_some()
            {
                return Err("invalid private Aeneas live arm binding".into());
            }
        }
        if linked.len() != self.arms().len() {
            return Err("Aeneas dispatch requires every independently checked live arm".into());
        }
        let targets = self
            .arms()
            .iter()
            .map(|arm| {
                by_tag
                    .get(&arm.tag)
                    .filter(|binding| binding.source == arm)
                    .map(|binding| (arm.tag, binding.function))
                    .ok_or("Aeneas live arm does not implement its exact original source role")
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(lower_dispatch(app, event, &targets))
    }
}

#[cfg(test)]
mod tests;
