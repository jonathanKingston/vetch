//! Bind a checked functional Boolean traversal to shared live Core effects.
use crate::sha256_hex;
use crate::{
    aeneas_drain::{
        LayoutTables,
        layout::{Compare, Field, Shape},
    },
    external_core::{BoolMapLayout, Effects, lower_conditional_bool_map},
    llbc as l,
    scalar_core::vectors::bounded_map::set_all,
};
use core_ir as c;
use serde::Deserialize;

#[derive(Clone, Copy)]
pub struct SourceFiles<'a> {
    pub lean: &'a [u8],
    pub lean_object: &'a [u8],
    pub llbc: &'a [u8],
}

pub struct SetAllArtifacts<'a> {
    pub witness: &'a [u8],
    pub source: SourceFiles<'a>,
}

/// These bytes must come from the caller's trusted Lean run reading the
/// original declarations. A manifest claim is not a trusted replay.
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
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    declaration: String,
    body: String,
    layout: Shape,
    vector_field: usize,
    bool_field: usize,
    artifacts: Stamps,
}

struct Roles<'a> {
    model: &'a str,
    model_fields: &'a [Field],
    row: &'a str,
    row_fields: &'a [Field],
}

impl Witness {
    fn roles(&self) -> Option<Roles<'_>> {
        let Shape::Record {
            nominal: model,
            fields: model_fields,
        } = &self.layout
        else {
            return None;
        };
        let Shape::Vector { element } = &model_fields.get(self.vector_field)?.kind else {
            return None;
        };
        let Shape::Record {
            nominal: row,
            fields: row_fields,
        } = element.as_ref()
        else {
            return None;
        };
        (model != row && matches!(row_fields.get(self.bool_field)?.kind, Shape::Bool)).then_some(
            Roles {
                model,
                model_fields,
                row,
                row_fields,
            },
        )
    }
}

fn path(meta: &l::ItemMeta) -> Option<Vec<&str>> {
    meta.name.iter().map(l::PathPart::ident).collect()
}

fn declaration_tail(name: &str) -> Option<(&str, Vec<&str>)> {
    let (namespace, tail) = name.split_once('.')?;
    let tail: Vec<_> = tail.split('.').collect();
    (!namespace.is_empty() && tail.iter().all(|part| !part.is_empty())).then_some((namespace, tail))
}

fn check_record(
    source: &l::Source,
    source_crate: &str,
    id: l::Id,
    name: &str,
    fields: &[Field],
) -> bool {
    let Some((_, tail)) = declaration_tail(name) else {
        return false;
    };
    let mut candidates = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|entry| entry.def_id == id);
    let Some(decl) = candidates.next() else {
        return false;
    };
    candidates.next().is_none()
        && decl.item_meta.is_local
        && !decl.item_meta.is_extern
        && path(&decl.item_meta)
            .is_some_and(|name| name.first() == Some(&source_crate) && name[1..] == tail)
        && decl.kind["Struct"].as_array().is_some_and(|actual| {
            actual.len() == fields.len()
                && actual
                    .iter()
                    .zip(fields)
                    .all(|(field, expected)| field["name"] == expected.name)
        })
}

pub struct CheckedSetAll(Witness, l::Id);

/// Join the first-order functional proof with the exact checked Rust write
/// schedule. The supplemental source check supplies the public timing of the
/// store before the cursor increment, which functional vector replacement
/// alone cannot establish.
pub fn prepare_set_all(
    input: SetAllArtifacts<'_>,
    replay: FunctionalReplay<'_>,
) -> Result<CheckedSetAll, String> {
    if input.witness != replay.witness {
        return Err("Aeneas set-all requires exact trusted functional replay".into());
    }
    let witness: Witness =
        serde_json::from_slice(input.witness).map_err(|error| error.to_string())?;
    if witness.format != "aeneas-live-set-all-v1"
        || !witness.artifacts.lean.matches(input.source.lean)
        || !witness
            .artifacts
            .lean_object
            .matches(input.source.lean_object)
        || !witness.artifacts.llbc.matches(input.source.llbc)
    {
        return Err("Aeneas set-all source bytes differ from the trusted witness".into());
    }
    let Some(roles) = witness.roles() else {
        return Err("invalid checked Model and row roles".into());
    };
    let Some((namespace, tail)) = declaration_tail(&witness.declaration) else {
        return Err("invalid Aeneas set-all declaration".into());
    };
    if [roles.model, roles.row, &witness.body]
        .into_iter()
        .any(|name| declaration_tail(name).is_none_or(|(owner, _)| owner != namespace))
    {
        return Err(
            "Aeneas set-all names must belong to the same source declaration module".into(),
        );
    }
    let source: l::Source =
        serde_json::from_slice(input.source.llbc).map_err(|error| error.to_string())?;
    let mut matches = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter_map(|decl| {
            let name = path(&decl.item_meta)?;
            (name.get(1..) == Some(tail.as_slice())).then_some((decl.def_id, name))
        });
    let (id, path) = matches
        .next()
        .ok_or("missing original indexed Rust declaration")?;
    if matches.next().is_some() {
        return Err("ambiguous original indexed Rust declaration".into());
    }
    let live = set_all::check(&source, id)?;
    if live.pointer_width != c::PointerWidth::Bits64
        || live.vector_field != witness.vector_field
        || live.item_field != witness.bool_field
        || !check_record(
            &source,
            path[0],
            live.model,
            roles.model,
            roles.model_fields,
        )
        || !check_record(&source, path[0], live.task, roles.row, roles.row_fields)
    {
        return Err(
            "the checked Rust traversal differs from the Aeneas field and type roles".into(),
        );
    }
    Ok(CheckedSetAll(witness, id))
}

impl CheckedSetAll {
    pub fn declaration(&self) -> &str {
        &self.0.declaration
    }

    pub(crate) fn source_id(
        &self,
        files: crate::aeneas_drain::SourceFiles<'_>,
    ) -> Result<l::Id, String> {
        if !self.0.artifacts.lean.matches(files.lean)
            || !self.0.artifacts.lean_object.matches(files.lean_object)
            || !self.0.artifacts.llbc.matches(files.llbc)
        {
            return Err("Aeneas Set All and Change require the same source artifacts".into());
        }
        Ok(self.1)
    }

    /// Lower a private live helper in the caller's checked App registry.
    /// Its Model stays caller-owned. Only the Boolean changed flag returns.
    pub fn lower(
        &self,
        layouts: &LayoutTables<'_>,
        function: c::FunctionId,
        capabilities: &mut Vec<c::HostCapability>,
        abi: &mut c::ExternalAbi,
    ) -> Result<c::Function, String> {
        let roles = self
            .0
            .roles()
            .ok_or("invalid checked Model and row roles")?;
        let lookup = |name| {
            let id = layouts.record_ids.get(name).copied()?;
            (layouts
                .record_ids
                .values()
                .filter(|value| **value == id)
                .count()
                == 1)
                .then_some(id)
        };
        let model = lookup(roles.model).ok_or("missing exact Aeneas Model layout for set-all")?;
        let row = lookup(roles.row).ok_or("missing exact Aeneas row layout for set-all")?;
        if !self.0.layout.matches(
            c::Type::Record(model),
            &Compare {
                records: layouts.records,
                enums: layouts.enums,
                nominal: Some(layouts),
            },
        ) {
            return Err("Aeneas set-all combined layouts differ from the checked source".into());
        }
        if abi.roots.contains(&function) {
            return Err("Aeneas set-all must be a private live helper".into());
        }
        Ok(lower_conditional_bool_map(
            BoolMapLayout {
                model,
                row,
                vector_field: self.0.vector_field,
                bool_field: self.0.bool_field,
            },
            &mut Effects {
                function,
                capabilities,
                abi,
            },
        ))
    }
}

#[cfg(test)]
mod tests;
