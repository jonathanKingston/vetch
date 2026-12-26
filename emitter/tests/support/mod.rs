//! Serialize the small, hand-built mutation fixtures as Charon declaration slots.
use serde_json::{Value, json};

pub fn synthetic_llbc(source: &Value) -> Vec<u8> {
    let mut doc = source.clone();
    for table in ["fun_decls", "type_decls", "trait_decls", "trait_impls"] {
        if let Some(entries) = doc["translated"]
            .get_mut(table)
            .and_then(Value::as_array_mut)
        {
            for entry in entries {
                if let Some(name) = entry.pointer_mut("/item_meta/name")
                    && let Value::Array(parts) = name.take()
                {
                    *name = parts.into_iter().fold(
                        Value::Null,
                        |parent, elem| json!({"Untagged": {"parent": parent, "elem": elem}}),
                    );
                }
                *entry = json!({"Ok":entry.take()});
            }
        }
    }
    serde_json::to_vec(&doc).unwrap()
}
