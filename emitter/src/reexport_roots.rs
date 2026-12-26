//! Resolve public spellings for a second, compiler-owned Cargo extraction.
//! A use item need not have a Charon declaration. File zero gives a hint
//! for where to look. The resulting LLBC still has to pass `requirements`.
use super::{exported, inert, sole_glob, source, unique};
use serde_json::Value;
use std::collections::BTreeSet;
use syn::{Item, UseTree, Visibility, ext::IdentExt};

// A single explicit import of the name. Even disabled or raw-identifier
// competitors count. Macros, adjusted visibility and deeper groups need
// additional resolution evidence.
fn single_import(items: &[Item], name: &str) -> bool {
    let mut count = 0;
    for item in items {
        match item {
            Item::Mod(m) if m.ident.unraw() != name && m.attrs.iter().all(inert) => {}
            Item::Fn(f) if f.sig.ident.unraw() != name && f.attrs.iter().all(inert) => {}
            Item::Use(u) if u.attrs.iter().all(inert) => {
                let mut leaf = &u.tree;
                while let UseTree::Path(p) = leaf {
                    leaf = &p.tree;
                }
                let mut visit = |leaf: &UseTree| match leaf {
                    UseTree::Name(n) if n.ident != "self" => {
                        count += usize::from(n.ident.unraw() == name);
                        true
                    }
                    UseTree::Rename(n) => n.rename.unraw() != name,
                    _ => false,
                };
                let valid = match leaf {
                    UseTree::Group(g) => g.items.iter().all(visit),
                    _ => visit(leaf),
                };
                if !valid {
                    return false;
                }
            }
            _ => return false,
        }
    }
    count == 1
}

fn candidate(items: &[Item], name: &str) -> Option<String> {
    let module = unique(items.iter().filter_map(|item| {
        let Item::Mod(m) = item else { return None };
        let id = m.ident.to_string();
        (id.is_ascii()
            && matches!(m.vis, Visibility::Inherited)
            && m.attrs.iter().all(inert)
            && (sole_glob(items, m, name)
                || (exported(items, &id, name) && single_import(items, name))))
        .then_some(id)
    }))
    .ok()?;
    unique(
        items
            .iter()
            .filter(|item| matches!(item, Item::Mod(m) if m.ident.unraw() == module)),
    )
    .ok()?;
    Some(module)
}

pub(super) fn resolve(doc: &Value, roots: &[&str]) -> Option<Vec<String>> {
    if doc["has_errors"] != false {
        return None;
    }
    let krate = &doc["translated"];
    let owner = krate["crate_name"].as_str()?;
    let root = source(krate["files"].as_array()?, owner, 0).ok()?;
    let mut names = BTreeSet::new();
    let mut paths = Vec::new();
    let mut changed = false;
    for &path in roots {
        let name = path.rsplit("::").next()?;
        if !names.insert(name) {
            return None;
        }
        if path.strip_prefix("crate::")? == name
            && let Some(module) = candidate(&root.ast.items, name)
        {
            paths.push(format!("crate::{module}::{name}"));
            changed = true;
        } else {
            paths.push(path.to_owned());
        }
    }
    changed.then_some(paths)
}
#[cfg(test)]
mod tests {
    use super::resolve;
    use serde_json::{Value, json};

    fn discovery(source: &str) -> Value {
        json!({"has_errors": false, "translated": {
            "crate_name":"pkg",
            "files": [{"id":0,"name":{"Local":"lib.rs"},"crate_name":"pkg","contents":source}],
        }})
    }

    #[test]
    fn public_names_resolve_to_one_module_before_the_definition_check() {
        for source in [
            "mod calc; pub use calc::score;",
            "mod calc; pub use self::calc::{score, other};",
            "mod calc {} pub use crate::calc::score;",
            "mod calc; pub use calc::*;",
        ] {
            let doc = discovery(&format!("pub fn root() {{}} {source}"));
            let paths = ["crate::root", "crate::score", "crate::m::direct"];
            assert_eq!(
                resolve(&doc, &paths).unwrap(),
                ["crate::root", "crate::calc::score", "crate::m::direct"]
            );
            assert!(resolve(&doc, &["crate::calc::score"]).is_none());
            assert!(resolve(&doc, &["crate::score", "crate::score"]).is_none());
            assert!(resolve(&doc, &["crate::calc::score", "crate::score"]).is_none());
        }
    }

    #[test]
    fn ambiguous_or_conditional_hints_do_not_start_another_extraction() {
        let select = |d: &Value| resolve(d, &["crate::score"]);
        for src in [
            "mod calc;",
            "pub mod calc;",
            "mod calc; use calc::score;",
            "mod calc; pub use calc::score as points;",
            "mod calc; pub use calc::points as score;",
            "mod calc; pub use calc::score; mod calc;",
            "mod calc; pub use calc::{score,score};",
            "mod calc; pub use calc::score; pub use calc::*;",
            "mod calc; pub use calc::*; mod other; pub use other::*;",
            "mod calc; pub use calc::score; pub fn r#score() {}",
            "mod calc; pub use calc::score; use other::foo as score;",
            "mod calc; pub use calc::score; include!(\"source.rs\");",
            "mod calc; #[cfg(any())] pub use calc::score;",
            "#[cfg(any())] mod calc; pub use calc::score;",
            "#[path=\"custom.rs\"] mod calc; pub use calc::score;",
            "#[macro_use] mod calc; pub use calc::score;",
            "mod calc; pub use calc::score; mod other; pub use other::score;",
        ] {
            assert!(select(&discovery(src)).is_none(), "{src}");
        }
        let mut d = discovery("mod calc; pub use calc::score;");
        d["has_errors"] = json!(true);
        assert!(select(&d).is_none());
        d["has_errors"] = json!(false);
        d["translated"]["files"][0]["crate_name"] = json!("unrelated");
        assert!(select(&d).is_none());
    }
}
