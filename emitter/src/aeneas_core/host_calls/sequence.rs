//! Admit only fresh, unaliased word vectors. Bindings name prior scalar
//! results or the unique current vector. Neither a helper nor an import
//! can receive the vector. Append is the only permitted consumer.
use crate::aeneas_core::parts;
use serde_json::{Value, json};

pub(super) fn choice(body: &Value) -> bool {
    let word = |path: &str| {
        body.pointer(path)
            .and_then(Value::as_u64)
            .and_then(|i| u32::try_from(i).ok())
    };
    let (Some(i), Some(test), Some(j), Some(other)) = (
        word("/1/1/1"),
        word("/1/2/1"),
        word("/2/1/1"),
        word("/3/1/1"),
    ) else {
        return false;
    };
    i < 2
        && j < 2
        && *body
            == json!([
                "branch",
                ["equal", ["param", i], ["literal", test]],
                ["ret", ["param", j]],
                ["ret", ["literal", other]]
            ])
}

fn word(value: &Value, scalar: &[bool]) -> bool {
    matches!(parts(value),Ok(("local",[i])) if i.as_u64().is_some_and(|i|
        i<scalar.len() as u64 && scalar[i as usize]))
}

pub(super) fn build(mut tree: &Value, host: &str, helpers: &[&str]) -> bool {
    let mut scalar = vec![];
    let mut receiver = json!(["vector_empty", "u32"]);
    let mut observed = false;
    loop {
        let append = |v: &Value| {
            matches!(parts(v),Ok(("vector_append",[ty,base,item]))
            if ty=="u32" && base==&receiver && word(item,&scalar))
        };
        let Ok(("bind", [ty, producer, next])) = parts(tree) else {
            return observed && append(tree);
        };
        if scalar.len() >= 32 {
            return false;
        }
        if ty == "u32" {
            let Ok(("call", [target, args])) = parts(producer) else {
                return false;
            };
            let (Some(target), Some(args)) = (target.as_str(), args.as_array()) else {
                return false;
            };
            match args.as_slice() {
                [value]
                    if target == host
                        && matches!(parts(value),Ok(("literal",[n]))
                    if n.as_u64().is_some_and(|n|u32::try_from(n).is_ok())) =>
                {
                    observed = true
                }
                [a, b] if helpers.contains(&target) && word(a, &scalar) && word(b, &scalar) => (),
                _ => return false,
            }
            scalar.push(true);
        } else if *ty == json!({"vector":"u32"}) && append(producer) {
            receiver = json!(["local", scalar.len()]);
            scalar.push(false);
        } else {
            return false;
        }
        tree = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ordered_calls_consume_only_the_latest_fresh_vector() {
        let body = json!(["bind","u32",["call","X.read",[["literal",10]]],
            ["bind",{"vector":"u32"},["vector_append","u32",["vector_empty","u32"],["local",0]],
            ["bind","u32",["call","X.pick",[["local",0],["local",0]]],
            ["vector_append","u32",["local",1],["local",2]]]]]);
        let check = |b: &Value| build(b, "X.read", &["X.pick"]);
        assert!(check(&body));
        for (path, wrong) in [
            ("/2/1", json!("Y.read")),
            ("/2/2/0", json!(["literal", 1u64 << 32])),
            ("/3/2/2", json!(["param", 0])),
            ("/3/2/3", json!(["local", 2])),
            ("/3/3/2/2/0", json!(["local", 1])),
            ("/3/3/2/1", json!("X.read")),
            ("/3/3/3/2", json!(["vector_empty", "u32"])),
            ("/3/3/3/3", json!(["local", 1])),
        ] {
            let mut bad = body.clone();
            *bad.pointer_mut(path).unwrap() = wrong;
            assert!(!check(&bad), "{path}");
        }
        let mut chain = json!([
            "vector_append",
            "u32",
            ["vector_empty", "u32"],
            ["local", 0]
        ]);
        for i in 1..=33 {
            chain = json!(["bind", "u32", ["call", "X.read", [["literal", i]]], chain]);
            assert_eq!(check(&chain), i <= 32);
        }
    }
}
