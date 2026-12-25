//! Prove that sharing a fixed word array inside a function cannot make a
//! Rust Copy observable. Only analyze straight-line code with fresh results.
//! A writable caller buffer can be indexed separately, but we never elide a
//! copy made through a reference or allow a borrow of a shared temporary.
use super::*;

fn words(ty: &V) -> bool {
    scalar(&ty["Untagged"]["Array"][0]) == "U32"
}

pub(super) fn shareable(ty: &V) -> bool {
    words(ty) || words(&ty["Untagged"]["Array"][0])
}

fn value(ty: &V) -> bool {
    words(ty) || matches!(scalar(ty), "U32" | "Usize")
}

pub(super) fn local_source(p: &V) -> bool {
    let proj = &p["kind"]["Projection"];
    p["kind"]["Local"].is_number()
        || (proj[0]["kind"]["Local"].is_number()
            && proj[1].get("Index").is_some()
            && shareable(&proj[0]["ty"]))
}

// The only non-local writes allowed are to scalar elements of a separate
// array reference argument. Without Ref/RawPtr statements a local array
// cannot acquire a writable alias.
fn destination(p: &V) -> bool {
    let proj = &p["kind"]["Projection"];
    let base = &proj[0]["kind"]["Projection"];
    p["kind"]["Local"].is_number()
        || (scalar(&p["ty"]) == "U32"
            && proj[1].get("Index").is_some()
            && base[1] == "Deref"
            && words(builders::pointee(&base[0]["ty"])))
}

// Bound both the recursion depth and the total work on a shared call graph.
// Running out of budget always falls back to ordinary copies.
pub(super) fn read_only_words(t: &V, d: &V) -> bool {
    check(t, d, 0, &mut 1024)
}

fn check(t: &V, d: &V, depth: usize, budget: &mut usize) -> bool {
    if depth > 12 || *budget == 0 {
        return false;
    }
    *budget -= 1;
    let sig = &d["signature"];
    let output = &sig["output"];
    let adt = &output["Untagged"]["Adt"];
    let unit = adt["builtin"] == "Tuple"
        && adt["generics"]["types"]
            .as_array()
            .is_some_and(Vec::is_empty);
    if !words(output) && !unit {
        return false;
    }
    let Ok(params) = list(&sig["inputs"]) else {
        return false;
    };
    if !params
        .iter()
        .all(|p| value(p) || (depth == 0 && words(builders::pointee(p))))
    {
        return false;
    }
    let Ok(body) = list(&d["body"]["Structured"]["body"]["statements"]) else {
        return false;
    };
    for stmt in body {
        let Ok((kind, x)) = tag(&stmt["kind"]) else {
            return false;
        };
        match kind {
            "StorageLive" | "StorageDead" | "Return" => (),
            "Assign" if destination(&x[0]) => {
                let Ok((op, _)) = tag(&x[1]) else {
                    return false;
                };
                if !matches!(op, "Use" | "BinaryOp" | "Aggregate") {
                    return false;
                }
                // A returned array must have fresh storage. A call may
                // also produce it if its callee meets this same rule.
                if x[0]["kind"]["Local"] == 0 && op != "Aggregate" {
                    return false;
                }
            }
            "Call" if x["dest"]["kind"]["Local"].is_number() => {
                let Ok(i) = id(&x["call"]["func"]["Regular"]["kind"]["Fun"]) else {
                    return false;
                };
                let callee = &t["fun_decls"][i];
                let Ok(name) = path(callee) else {
                    return false;
                };
                if !matches!(
                    name.as_str(),
                    "core::num::wrapping_add" | "core::num::rotate_right"
                ) && !check(t, callee, depth + 1, budget)
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}
// Only populated in the straight-line subset checked above. There are no
// joins or borrows of locals, and calls can only replace their destination.
#[derive(Default)]
pub(super) struct Indices(std::collections::BTreeMap<usize, usize>);

impl Indices {
    pub(super) fn forget(&mut self, local: &V) {
        if let Ok(i) = id(local) {
            self.0.remove(&i);
        }
    }

    pub(super) fn update(&mut self, key: &str, x: &V) {
        match key {
            "Assign" => {
                let local = &x[0]["kind"]["Local"];
                self.forget(local);
                if let (Ok(i), Ok(n)) = (id(local), size(&x[1]["Use"][0]["Const"])) {
                    self.0.insert(i, n);
                }
            }
            "Call" => self.forget(&x["dest"]["kind"]["Local"]),
            _ => (),
        }
    }

    pub(super) fn resolve(&self, ty: &V, offset: &V) -> Option<usize> {
        let n = match tag(offset).ok()? {
            ("Const", c) => {
                literal(c).ok()?;
                size(c).ok()?
            }
            ("Copy", pair) => *self.0.get(&id(&pair[0]["kind"]["Local"]).ok()?)?,
            _ => return None,
        };
        let len = size(&ty["Untagged"]["Array"][1]).ok()?;
        (n < len).then_some(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn example() -> V {
        let words = json!({"Untagged":{"Array":[{"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}},null]}});
        json!({
            "item_meta":{"name":[{"Ident":["example",0]}]},
            "signature":{"inputs":[words],"output":words},
            "body":{"Structured":{"body":{"statements":[
                {"kind":{"Assign":[{"kind":{"Local":0}}, {"Aggregate":[{"Array":null},[]]}]}},
                {"kind":"Return"}
            ]}}}
        })
    }

    #[test]
    fn require_fresh_result_and_no_local_mutations_or_borrows() {
        let mut f = example();
        assert!(read_only_words(&V::Null, &f));
        for bad in [
            json!({"Assign":[{"kind":{"Local":0}},{"Use":[]}] }),
            json!({"Assign":[{"kind":{"Local":2}},{"Ref":[]}] }),
            json!({"Assign":[{"kind":{"Projection":[{"kind":{"Local":1}},{"Index":{}}]}},{"Use":[]}] }),
            json!({"Loop":{}}),
        ] {
            f["body"]["Structured"]["body"]["statements"][0]["kind"] = bad;
            assert!(!read_only_words(&V::Null, &f));
        }
    }

    #[test]
    fn require_read_only_callees() {
        let mut f = example();
        f["body"]["Structured"]["body"]["statements"][0]["kind"] = json!({
            "Call":{"dest":{"kind":{"Local":0}}, "call":{"func":{"Regular":{"kind":{"Fun":0}}}}}
        });
        assert!(read_only_words(&json!({"fun_decls":[example()]}), &f));
        assert!(!read_only_words(&json!({"fun_decls":[f]}), &f));
        assert!(!read_only_words(&V::Null, &f));
    }

    #[test]
    fn only_fold_in_bounds_live_literal_offsets() {
        let mut indices = Indices::default();
        let n = |x: &str| json!({"Untagged":{"kind":{"Integer":{"Unsigned":["Usize",x]}}}});
        let ty = json!({"Untagged":{"Array":[null,n("4")]}});
        let p = json!({"kind":{"Local":3}});
        let offset = json!({"Copy":[p,null]});
        assert_eq!(indices.resolve(&ty, &json!({"Const":n("3")})), Some(3));
        assert_eq!(indices.resolve(&ty, &json!({"Const":n("4")})), None);
        let assign = |x: &str| json!([p,{"Use":[{"Const":n(x)}]}]);
        assert_eq!(indices.resolve(&ty, &offset), None);
        indices.update("Assign", &assign("3"));
        assert_eq!(indices.resolve(&ty, &offset), Some(3));
        assert_eq!(indices.resolve(&V::Null, &offset), None);
        indices.update("Assign", &assign("4"));
        assert_eq!(indices.resolve(&ty, &offset), None);
        indices.update("Assign", &assign("1"));
        indices.update("Call", &json!({"dest":p}));
        assert_eq!(indices.resolve(&ty, &offset), None);
        indices.update("Assign", &assign("0"));
        indices.update("Assign", &json!([p,{"BinaryOp":[]}]));
        assert_eq!(indices.resolve(&ty, &offset), None);
    }
}
