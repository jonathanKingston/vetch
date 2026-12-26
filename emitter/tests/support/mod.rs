//! Serialize the small, hand-built mutation fixtures as Charon declaration slots.
use serde_json::{Value, json};

pub fn synthetic_llbc(source: &Value) -> Vec<u8> {
    let mut doc = source.clone();
    for table in [
        "fun_decls",
        "type_decls",
        "global_decls",
        "trait_decls",
        "trait_impls",
    ] {
        if let Some(entries) = doc["translated"]
            .get_mut(table)
            .and_then(Value::as_array_mut)
        {
            for entry in entries {
                link_name(entry);
                if let Some(methods) = entry.get_mut("methods").and_then(Value::as_array_mut) {
                    for method in methods {
                        if let Some(inner) = method.get_mut("skip_binder") {
                            link_name(inner);
                        }
                    }
                }
                *entry = json!({"Ok":entry.take()});
            }
        }
    }
    serde_json::to_vec(&doc).unwrap()
}

fn link_name(decl: &mut Value) {
    if let Some(name) = decl.pointer_mut("/item_meta/name")
        && let Value::Array(parts) = name.take()
    {
        *name = parts.into_iter().fold(
            Value::Null,
            |parent, elem| json!({"Untagged": {"parent": parent, "elem": elem}}),
        );
    }
}
