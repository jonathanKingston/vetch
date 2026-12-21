//! The on-disk Charon tables are indexed by declaration ID. Keep missing
//! entries in place and expand linked names once, before either specialization
//! or typed decoding. The original bytes remain the authority for certificates.
use super::Source;
use serde::{Deserialize, de::Error};
use serde_json::Value;

#[derive(Deserialize)]
pub(crate) struct File {
    charon_version: String,
    #[serde(default)]
    has_errors: bool,
    #[serde(deserialize_with = "tables")]
    pub translated: Value,
}

impl TryFrom<File> for Source {
    type Error = serde_json::Error;
    fn try_from(file: File) -> Result<Self, Self::Error> {
        Ok(Self {
            charon_version: file.charon_version,
            has_errors: file.has_errors,
            translated: serde_json::from_value(file.translated)?,
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Component {
    parent: Value,
    elem: Value,
}

pub(crate) fn path(mut name: Value) -> serde_json::Result<Value> {
    let mut parts = Vec::new();
    loop {
        let super::Untagged::Untagged(Component { parent, elem }) = serde_json::from_value(name)?;
        parts.push(elem);
        if parent.is_null() {
            parts.reverse();
            return Ok(Value::Array(parts));
        }
        name = parent;
    }
}

#[derive(Deserialize)]
enum Omission {
    NotUsed,
    Excluded,
    Removed,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Missing {
    name: Value,
    #[serde(rename = "reason")]
    _reason: Omission,
}

fn declaration(slot: Value) -> serde_json::Result<Value> {
    match serde_json::from_value::<Result<Value, Missing>>(slot)? {
        Ok(mut decl) => {
            if !decl.is_object() {
                return Err(serde_json::Error::custom("invalid Charon declaration"));
            }
            if let Some(name) = decl.pointer_mut("/item_meta/name") {
                *name = path(name.take())?;
            }
            Ok(decl)
        }
        Err(Missing { name, .. }) => {
            // Translation failures are not ordinary holes in the index.
            path(name)?;
            Ok(Value::Null)
        }
    }
}

fn tables<'de, D: serde::Deserializer<'de>>(input: D) -> Result<Value, D::Error> {
    let mut krate = Value::deserialize(input)?;
    for table in [
        "fun_decls",
        "type_decls",
        "global_decls",
        "trait_decls",
        "trait_impls",
    ] {
        if let Some(slots) = krate.get_mut(table).and_then(Value::as_array_mut) {
            for slot in slots {
                *slot = declaration(slot.take()).map_err(D::Error::custom)?;
            }
        }
    }
    Ok(krate)
}
