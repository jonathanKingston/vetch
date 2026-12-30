//! The on-disk Charon tables are indexed by declaration ID. Keep missing
//! entries in place and expand linked names once, before either specialization
//! or typed decoding. The original bytes remain the authority for certificates.
use super::Source;
use serde::{Deserialize, de::Error};
use serde_json::{Value, json};
use std::{collections::HashMap, sync::Mutex};

/// Charon no longer supplies a full item-name table. Retain exact paths
/// (including disambiguators and impl binders) from the indexed declarations.
/// Short names are only available for a subset of the crate's definitions.
#[derive(Default)]
pub(crate) struct Paths {
    rows: Vec<(Value, usize, Value)>,
    singletons: Mutex<HashMap<Value, Value>>,
}

impl Paths {
    pub(crate) fn collect(krate: &Value) -> Self {
        let mut paths = Vec::new();
        for (table, kind) in [
            ("fun_decls", "Fun"),
            ("type_decls", "Type"),
            ("global_decls", "Global"),
            ("trait_decls", "TraitDecl"),
            ("trait_impls", "TraitImpl"),
        ] {
            if let Some(slots) = krate[table].as_array() {
                for (index, decl) in slots.iter().enumerate() {
                    if let Some(id) = decl.get("def_id") {
                        paths.push((json!({(kind):id}), index, decl["item_meta"]["name"].clone()));
                    }
                }
            }
        }
        Self {
            rows: paths,
            singletons: Mutex::default(),
        }
    }

    pub(crate) fn get(&self, key: &Value) -> Option<&Value> {
        let mut matches = self.rows.iter().filter(|(k, _, _)| k == key);
        let (_, index, path) = matches.next()?;
        let id = key.as_object()?.values().next()?;
        (id == *index && path.is_array() && matches.next().is_none()).then_some(path)
    }

    /// Only the specified slots may carry this path. A global and its
    /// initializer are permitted to share a name.
    pub(crate) fn identifies(&self, keys: &[Value], path: &Value) -> bool {
        // Repeated trait checks share the same immutable declaration table.
        // Reuse only a proven sole owner and compare the complete path again.
        if let [key] = keys
            && let Ok(known) = self.singletons.lock()
            && let Some(actual) = known.get(key)
        {
            return actual == path;
        }
        let valid = keys.iter().all(|k| self.get(k) == Some(path))
            && self
                .rows
                .iter()
                .all(|(k, _, p)| p != path || keys.contains(k));
        if valid
            && let [key] = keys
            && let Ok(mut known) = self.singletons.lock()
        {
            known.insert(key.clone(), path.clone());
        }
        valid
    }
}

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
        let paths = Paths::collect(&file.translated);
        let mut translated: super::Translated = serde_json::from_value(file.translated)?;
        translated.paths = paths;
        Ok(Self {
            charon_version: file.charon_version,
            has_errors: file.has_errors,
            translated,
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
            if let Some(methods) = decl.get_mut("methods").and_then(Value::as_array_mut) {
                for method in methods {
                    if let Some(name) = method.pointer_mut("/skip_binder/item_meta/name") {
                        *name = path(name.take())?;
                    }
                }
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

pub(crate) fn tables<'de, D: serde::Deserializer<'de>>(input: D) -> Result<Value, D::Error> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn cached_owners_are_exact_and_local_to_the_table() {
        let key = json!({"Fun":0});
        let path = json!([{"Ident":["price",0]}]);
        let other = json!([{"Ident":["price",1]}]);
        let decl = |id: usize, name: &Value| json!({"def_id":id,"item_meta":{"name":name}});
        let keys = std::slice::from_ref(&key);
        let mut input = json!({"fun_decls":[decl(0,&path)]});
        let sole = Paths::collect(&input);
        assert!(!sole.identifies(keys, &other));
        assert!(sole.identifies(keys, &path));
        assert_eq!(sole.singletons.lock().unwrap().get(&key), Some(&path));
        assert!(!sole.identifies(keys, &other));
        assert!(sole.identifies(keys, &path));

        // A global and its initializer may share a path, but neither is sole.
        input["global_decls"] = json!([decl(0, &path)]);
        let shared = Paths::collect(&input);
        let both = [key.clone(), json!({"Global":0})];
        assert!(shared.identifies(&both, &path));
        assert!(!shared.identifies(keys, &path));
        assert!(shared.singletons.lock().unwrap().is_empty());
        assert!(sole.identifies(keys, &path));

        input["global_decls"] = json!([decl(3, &path)]);
        assert!(!Paths::collect(&input).identifies(keys, &path));
        input["global_decls"] = json!([]);
        input["fun_decls"] = json!([decl(0, &path), decl(0, &other)]);
        assert!(!Paths::collect(&input).identifies(keys, &path));
    }

    #[test]
    fn preserve_slots_and_path_disambiguators() {
        let root = json!({"Untagged":{"parent":null,"elem":{"Ident":["root",0]}}});
        let leaf = json!({"Untagged":{"parent":root,"elem":{"Ident":["f",2]}}});
        let mut slots: Vec<_> = ["NotUsed", "Excluded", "Removed"]
            .map(|reason| json!({"Err":{"name":root,"reason":reason}}))
            .into();
        slots.push(json!({"Ok":{"def_id":3,"item_meta":{"name":leaf}}}));
        let doc: File = serde_json::from_value(json!({"charon_version":"0.1.343",
            "translated":{"fun_decls":slots}}))
        .unwrap();
        assert_eq!(
            doc.translated["fun_decls"],
            json!([null,null,null,
            {"def_id":3,"item_meta":{"name":[{"Ident":["root",0]},{"Ident":["f",2]}]}}])
        );
    }

    #[test]
    fn reject_unwrapped_or_malformed_input() {
        let name = json!({"Untagged":{"parent":null,"elem":{"Ident":["root",0]}}});
        for slot in [
            Value::Null,
            json!({"def_id":0}),
            json!({"Ok":null}),
            json!({"Ok":{},"Err":{"name":name,"reason":"NotUsed"}}),
            json!({"Err":{"name":name,"reason":"TranslationError"}}),
            json!({"Err":{"name":null,"reason":"Removed"}}),
            json!({"Ok":{"item_meta":{"name":[{"Ident":["root",0]}]}}}),
            json!({"Ok":{"item_meta":{"name":{"Untagged":{"elem":{"Ident":["root",0]}}}}}}),
        ] {
            assert!(declaration(slot.clone()).is_err(), "accepted {slot}");
        }
    }
}
