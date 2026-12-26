//! Visibility evidence for explicitly selected public functions and flat JS
//! exports from one Rust module below the crate root. Consume only the
//! source bundled in the LLBC file.
//! No path in the input is opened. Charon's exported bit alone does not
//! distinguish a same-name re-export from a rename.
use proc_macro2::LineColumn;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};
use syn::{
    Attribute, Expr, Item, ItemMod, Lit, Meta, Token, UseTree, Visibility, ext::IdentExt,
    punctuated::Punctuated, spanned::Spanned,
};

#[path = "cargo_roots.rs"]
mod cargo_roots;
#[path = "reexport_roots.rs"]
mod reexport_roots;
pub use cargo_roots::from_cargo;

type Features = BTreeSet<String>;

/// The extraction and the compiler-checked guard requirements stay together.
/// Ordinary LLBC files always enter with no external feature evidence.
pub struct Input {
    bytes: Vec<u8>,
    checked: Features,
}
impl Input {
    pub fn raw(bytes: Vec<u8>) -> Self {
        Self {
            bytes,
            checked: Features::new(),
        }
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn into_text(self) -> Result<String, String> {
        String::from_utf8(self.bytes).map_err(|e| e.to_string())
    }

    pub fn verify(&self, owner: &str, selected: &[(usize, &str, &str)]) -> Check<()> {
        if self.checked.is_empty() {
            return verify(&self.bytes, owner, selected);
        }
        let document = decode(&self.bytes).map_err(|_| REFUSED)?;
        verify_document(&document, owner, selected)?
            .is_subset(&self.checked)
            .then_some(())
            .ok_or(REFUSED)
    }
}

const REFUSED: &str = "missing public module or same-name re-export evidence";
type Check<T> = Result<T, &'static str>;

fn unique<T>(mut items: impl Iterator<Item = T>) -> Check<T> {
    let value = items.next().ok_or(REFUSED)?;
    items.next().is_none().then_some(value).ok_or(REFUSED)
}

fn inert(attr: &Attribute) -> bool {
    ["allow", "warn", "deny", "forbid", "expect", "doc"]
        .iter()
        .any(|name| attr.path().is_ident(name))
}

fn modifier(attrs: &[Attribute]) -> Check<Option<&Attribute>> {
    let mut attrs = attrs.iter().filter(|a| !inert(a));
    let first = attrs.next();
    attrs.next().is_none().then_some(first).ok_or(REFUSED)
}

fn string_value(meta: &Meta, key: &str) -> Option<String> {
    let Meta::NameValue(kv) = meta else {
        return None;
    };
    let Expr::Lit(expr) = &kv.value else {
        return None;
    };
    let Lit::Str(lit) = &expr.lit else {
        return None;
    };
    (kv.path.is_ident(key) && expr.attrs.is_empty() && lit.suffix().is_empty()).then(|| lit.value())
}

// Only crate-level settings that cannot substitute a module, disable an
// item or rename it. Never admit cfg_attr on a use, module or function.
fn crate_setting(attr: &Attribute) -> bool {
    if matches!(&attr.meta, Meta::Path(p) if p.is_ident("no_std")) {
        return true;
    }
    if !attr.path().is_ident("cfg_attr") {
        return false;
    }
    let Ok(args) = attr.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated) else {
        return false;
    };
    if args.len() < 2 {
        return false;
    }
    // Never infer whether a setting was active. Check each payload even
    // when its predicate might be false. Keep the predicate grammar small.
    let simple = |m: &Meta| {
        string_value(m, "feature").is_some_and(|s| !s.is_empty())
            || matches!(m, Meta::Path(p) if p.is_ident("test") || p.is_ident("docsrs"))
    };
    let negated = matches!(&args[0], Meta::List(m) if m.path.is_ident("not")
        && m.parse_args::<Meta>().is_ok_and(|inner|
            simple(&inner) || matches!(&inner, Meta::List(group) if group.path.is_ident("any")
                && group.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                    .is_ok_and(|args| !args.is_empty() && args.iter().all(simple)))));
    if !simple(&args[0]) && !negated {
        return false;
    }
    args.iter().skip(1).all(|setting| match setting {
        Meta::Path(p) => p.is_ident("no_std"),
        Meta::List(m) => {
            ["allow", "warn", "deny", "forbid", "feature"]
                .iter()
                .any(|name| m.path.is_ident(name))
                && m.parse_args_with(Punctuated::<syn::Path, Token![,]>::parse_terminated)
                    .is_ok_and(|names| !names.is_empty())
        }
        _ => false,
    })
}

fn exported(items: &[Item], module: &str, name: &str) -> bool {
    let same = |leaf: &UseTree| matches!(leaf, UseTree::Name(n) if n.ident == name);
    items.iter().any(|item| {
        let Item::Use(item) = item else { return false };
        // Only crate-root uses reach this matcher. Either qualifier denotes
        // that root, and the next segment must still name the module.
        let tree = match &item.tree {
            UseTree::Path(p) if p.ident == "self" || p.ident == "crate" => p.tree.as_ref(),
            tree => tree,
        };
        let UseTree::Path(path) = tree else {
            return false;
        };
        matches!(item.vis, Visibility::Public(_))
            && item.attrs.iter().all(inert)
            && item.leading_colon.is_none()
            && path.ident == module
            && match path.tree.as_ref() {
                UseTree::Group(group) => group.items.iter().any(same),
                leaf => same(leaf),
            }
    })
}

// A single wildcard can establish a same-name export only when the
// complete root namespace rules out shadowing. Require an unconditional
// external module and inspect even cfg-disabled siblings for conflicts.
fn sole_glob(items: &[Item], module: &ItemMod, name: &str) -> bool {
    if module.content.is_some()
        || !matches!(module.vis, Visibility::Inherited)
        || !module.attrs.iter().all(inert)
    {
        return false;
    }
    let ordinary = |attrs: &[Attribute]| attrs.iter().all(|a| inert(a) || a.path().is_ident("cfg"));
    let mut found = false;
    for item in items {
        match item {
            Item::Mod(m)
                if m.content.is_none() && ordinary(&m.attrs) && m.ident.unraw() != name => {}
            Item::Fn(f) if f.sig.ident.unraw() != name && f.attrs.iter().all(inert) => {}
            Item::Use(u) if u.leading_colon.is_none() => {
                if let UseTree::Path(p) = &u.tree
                    && p.ident == module.ident
                    && matches!(p.tree.as_ref(), UseTree::Glob(_))
                {
                    if found
                        || !matches!(u.vis, Visibility::Public(_))
                        || !u.attrs.iter().all(inert)
                    {
                        return false;
                    }
                    found = true;
                    continue;
                }
                if !matches!(u.vis, Visibility::Inherited) || !ordinary(&u.attrs) {
                    return false;
                }
                let mut leaf = &u.tree;
                while let UseTree::Path(p) = leaf {
                    leaf = p.tree.as_ref();
                }
                let UseTree::Name(n) = leaf else {
                    return false;
                };
                let ident = n.ident.unraw();
                if ident == name || ident == module.ident.unraw() || ident == "self" {
                    return false;
                }
            }
            _ => return false,
        }
    }
    found
}

fn function_module(items: &[Item], name: &str) -> bool {
    let mut selected = 0;
    for item in items {
        let Item::Fn(f) = item else {
            return false;
        };
        if !f
            .attrs
            .iter()
            .all(|a| inert(a) || matches!(&a.meta,Meta::Path(p) if p.is_ident("inline")))
        {
            return false;
        }
        selected += usize::from(f.sig.ident.unraw() == name);
    }
    selected == 1
}

struct SourceFile<'a> {
    id: usize,
    path: &'a str,
    contents: &'a str,
    ast: syn::File,
}

fn source<'a>(files: &'a [Value], owner: &str, id: usize) -> Check<SourceFile<'a>> {
    let row = files.get(id).ok_or(REFUSED)?;
    let path = row["name"]["Local"].as_str().ok_or(REFUSED)?;
    if row["id"] != id
        || row["crate_name"] != owner
        || files.iter().filter(|f| f["name"]["Local"] == path).count() != 1
    {
        return Err(REFUSED);
    }
    let contents = row["contents"].as_str().ok_or(REFUSED)?;
    let ast = syn::parse_file(contents).map_err(|_| REFUSED)?;
    if !ast
        .attrs
        .iter()
        .all(|a| inert(a) || (id == 0 && crate_setting(a)))
    {
        return Err(REFUSED);
    }
    Ok(SourceFile {
        id,
        path,
        contents,
        ast,
    })
}

// LLBC has no Cargo feature list. For a guarded module the extracted
// declaration can witness the active branch only if nothing else in the
// root can generate a competing module, e.g. through include! or a macro.
fn external_modules_only(root: &syn::File) -> bool {
    root.items.iter().all(|item| {
        matches!(item, Item::Mod(m) if m.content.is_none()
            && m.attrs.iter().all(|a| inert(a) || a.path().is_ident("cfg")))
    })
}

fn module_file(
    files: &[Value],
    root: &SourceFile<'_>,
    item: &ItemMod,
    needs: &mut Features,
) -> Check<usize> {
    let mut path = None;
    if let Some(attr) = modifier(&item.attrs)? {
        if attr.path().is_ident("cfg") {
            let guard = attr.parse_args::<Meta>().map_err(|_| REFUSED)?;
            if !matches!(item.vis, Visibility::Public(_))
                || item.ident != string_value(&guard, "feature").ok_or(REFUSED)?
            {
                return Err(REFUSED);
            }
            if !external_modules_only(&root.ast) {
                // Defer this obligation only. Every path, visibility, spelling,
                // span and uniqueness check remains mandatory.
                needs.insert(item.ident.to_string());
            }
        } else {
            path = Some(string_value(&attr.meta, "path").ok_or(REFUSED)?);
        }
    }
    let base = Path::new(root.path).parent().ok_or(REFUSED)?;
    let paths = match path {
        Some(path) => vec![base.join(path)],
        None => vec![
            base.join(format!("{}.rs", item.ident)),
            base.join(format!("{}/mod.rs", item.ident)),
        ],
    };
    unique(files.iter().enumerate().filter_map(|(i, file)| {
        let name = file["name"]["Local"].as_str()?;
        paths.iter().any(|p| p.to_str() == Some(name)).then_some(i)
    }))
}

fn point(p: LineColumn) -> Value {
    json!({"line": p.line, "col": p.column})
}

fn location(file: usize, start: LineColumn, end: LineColumn) -> Value {
    json!({"Untagged": {
        "data":{"file_id":file, "beg":point(start), "end":point(end)},
        "generated_from_span":null
    }})
}

fn function_attrs(attrs: &[Attribute], file: usize, info: &Value) -> Check<()> {
    // Charon omits the lint-only #[must_use] but retains the precise
    // inline kind and its span. Accept the bare marker only on functions.
    let attributes = info["attributes"].as_array().ok_or(REFUSED)?;
    let mut recorded = attributes.iter().filter_map(|a| a["Builtin"].get("Inline"));
    let mut must_use = false;
    let mut inline = None;
    for attr in attrs.iter().filter(|a| !inert(a)) {
        let kind = match &attr.meta {
            Meta::Path(p) if !must_use && p.is_ident("must_use") => {
                must_use = true;
                continue;
            }
            Meta::Path(p) if p.is_ident("inline") => "Hint",
            Meta::List(list)
                if list.path.is_ident("inline")
                    && matches!(list.delimiter, syn::MacroDelimiter::Paren(_))
                    && list
                        .parse_args::<syn::Ident>()
                        .is_ok_and(|name| name == "always") =>
            {
                "Always"
            }
            _ => return Err(REFUSED),
        };
        let span = attr.span();
        let expected = json!([kind, location(file, span.start(), span.end())]);
        if inline.replace(kind).is_some() || recorded.next() != Some(&expected) {
            return Err(REFUSED);
        }
    }
    if info["inline"] != json!(inline) {
        return Err(REFUSED);
    }
    recorded.next().is_none().then_some(()).ok_or(REFUSED)
}

fn function(items: &[Item], file: &SourceFile<'_>, name: &str, meta: &Value) -> Check<()> {
    let def = unique(items.iter().filter_map(|item| match item {
        Item::Fn(f) if f.sig.ident == name => Some(f),
        _ => None,
    }))?;
    // Rustc begins the definition at pub, after documentation and lint attributes.
    let start = def.vis.span();
    let end = def.block.brace_token.span.close();
    let text = file
        .contents
        .get(start.byte_range().start..end.byte_range().end)
        .ok_or(REFUSED)?;
    function_attrs(&def.attrs, file.id, &meta["attr_info"])?;
    if !matches!(def.vis, Visibility::Public(_))
        || meta["span"] != location(file.id, start.start(), end.end())
        || meta["source_text"] != text
    {
        return Err(REFUSED);
    }
    Ok(())
}

// Use the same indexed slots and linked-path decoder as the typed reader.
// Keep the raw envelope so a missing has_errors is never treated as false.
fn decode(input: &[u8]) -> serde_json::Result<Value> {
    let mut doc: Value = serde_json::from_slice(input)?;
    let raw = doc.get_mut("translated").ok_or_else(|| {
        <serde_json::Error as serde::de::Error>::custom("missing translated crate")
    })?;
    *raw = crate::llbc::wire::tables(raw.take())?;
    Ok(doc)
}

/// The caller already checked locality, visibility, normal bodies, path
/// disambiguators and unique names. Check the full path in its indexed slot,
/// the independently indexed short name and the public Rust definition.
pub fn verify(input: &[u8], owner: &str, selected: &[(usize, &str, &str)]) -> Check<()> {
    let document = decode(input).map_err(|_| REFUSED)?;
    verify_document(&document, owner, selected)?
        .is_empty()
        .then_some(())
        .ok_or(REFUSED)
}

fn exported_path(names: &[Value], index: usize, decl: &Value, expected: Value) -> Check<()> {
    let meta = &decl["item_meta"];
    let key = json!({"Fun":index});
    let item = unique(names.iter().filter(|n| n["key"] == key))?;
    let short = expected
        .as_array()
        .and_then(|path| path.last())
        .ok_or(REFUSED)?;
    if item["value"] != json!({"Untagged":{"parent":null,"elem":short}})
        || meta["name"] != expected
        || decl["def_id"] != index
        || meta["attr_info"]["exported"] != true
        || meta["attr_info"].get("rename") != Some(&Value::Null)
        || meta["has_errors"] != false
    {
        return Err(REFUSED);
    }
    Ok(())
}

fn verify_document(
    document: &Value,
    owner: &str,
    selected: &[(usize, &str, &str)],
) -> Check<Features> {
    let mut needs = Features::new();
    let krate = &document["translated"];
    if document["has_errors"] != false || krate["crate_name"] != owner {
        return Err(REFUSED);
    }
    let files = krate["files"].as_array().ok_or(REFUSED)?;
    let names = krate["short_names"].as_array().ok_or(REFUSED)?;
    let root = source(files, owner, 0)?;
    let mut modules = BTreeMap::new();
    for &(index, module, name) in selected {
        let decl = &krate["fun_decls"][index];
        let meta = &decl["item_meta"];
        let path = json!([{"Ident":[owner,0]}, {"Ident":[module,0]}, {"Ident":[name,0]}]);
        exported_path(names, index, decl, path)?;
        let item = unique(root.ast.items.iter().filter_map(|item| match item {
            Item::Mod(m) if m.ident.unraw() == module => Some(m),
            _ => None,
        }))?;
        let glob =
            !matches!(item.vis, Visibility::Public(_)) && !exported(&root.ast.items, module, name);
        if glob && !sole_glob(&root.ast.items, item, name) {
            return Err(REFUSED);
        }
        if let Some((_, items)) = &item.content {
            if !item.attrs.iter().all(inert) {
                return Err(REFUSED);
            }
            function(items, &root, name, meta)?;
        } else {
            let id = module_file(files, &root, item, &mut needs)?;
            let file = match modules.entry(id) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    e.insert(source(files, owner, id)?)
                }
            };
            if glob && !function_module(&file.ast.items, name) {
                return Err(REFUSED);
            }
            function(&file.ast.items, file, name, meta)?;
        }
    }
    Ok(needs)
}

/// Resolve the exact Charon starting paths before the shared emitter
/// flattens names. Transitive callees can themselves be public, or share a
/// name with a requested function in a different module.
pub fn selected_names(input: &[u8], paths: &[&str]) -> Result<Vec<String>, String> {
    let document = decode(input).map_err(|e| format!("LLBC JSON: {e}"))?;
    select(&document, paths)
}

fn select(document: &Value, paths: &[&str]) -> Result<Vec<String>, String> {
    let (names, needs) = requirements(document, paths)?;
    if !needs.is_empty() {
        return Err(REFUSED.into());
    }
    Ok(names)
}

fn requirements(document: &Value, paths: &[&str]) -> Result<(Vec<String>, Features), String> {
    if document["has_errors"] != false {
        return Err("expected error-free selected LLBC".into());
    }
    let krate = &document["translated"];
    let owner = krate["crate_name"].as_str().ok_or("missing crate name")?;
    let functions = krate["fun_decls"].as_array().ok_or("missing functions")?;
    let items = krate["short_names"]
        .as_array()
        .ok_or("missing item names")?;
    let mut names = BTreeMap::new();
    for path in paths {
        let parts: Vec<_> = path.split("::").collect();
        let (module, name) = match parts.as_slice() {
            ["crate", name] => (None, *name),
            ["crate", module, name] => (Some(*module), *name),
            _ => return Err(format!("invalid starting path {path}")),
        };
        if names.insert(name, module).is_some() {
            return Err(format!("duplicate starting name {name}"));
        }
    }
    let mut nested = vec![];
    for (&name, &module) in &names {
        let (index, decl) = unique(functions.iter().enumerate().filter(|(_, decl)| {
            let meta = &decl["item_meta"];
            meta["is_local"] == true
                && meta["is_extern"] == false
                && meta["attr_info"]["public"] == true
                && decl["src"] == "Normal"
                && meta["name"]
                    .as_array()
                    .and_then(|parts| parts.last())
                    .is_some_and(|part| part["Ident"][0] == name)
        }))
        .map_err(|_| format!("missing or ambiguous public root {name}"))?;
        if let Some(module) = module {
            nested.push((index, module, name));
        } else {
            let path = json!([{"Ident":[owner,0]}, {"Ident":[name,0]}]);
            exported_path(items, index, decl, path).map_err(|_| {
                format!("expected an exported function at the requested path for {name}")
            })?;
        }
    }
    let needs = if nested.is_empty() {
        Features::new()
    } else {
        verify_document(document, owner, &nested)?
    };
    Ok((names.into_keys().map(str::to_owned).collect(), needs))
}

#[cfg(test)]
mod tests {
    use super::{exported, select as selected_names};
    use serde_json::{Value, json};

    #[test]
    fn explicit_root_reexports() {
        let accepts = |source| {
            let file = syn::parse_file(source).unwrap();
            exported(&file.items, "operations", "twice")
        };
        for source in [
            "pub use operations::twice;",
            "pub use self::operations::twice;",
            "pub use crate::operations::{other, twice};",
        ] {
            assert!(accepts(source), "{source}");
        }
        for source in [
            "pub use ::operations::twice;",
            "pub use super::operations::twice;",
            "pub use self::crate::operations::twice;",
            "pub use crate::nested::operations::twice;",
            "pub use self::operations::*;",
            "pub use crate::operations::{other as twice};",
            "pub(crate) use self::operations::twice;",
            "#[cfg(any())] pub use crate::operations::twice;",
        ] {
            assert!(!accepts(source), "{source}");
        }
    }

    fn external(root: &str, file: &str) -> Value {
        let text = "pub fn score() {}";
        let name = json!([{"Ident":["demo",0]}, {"Ident":["calc",0]}, {"Ident":["score",0]}]);
        let span = |line: usize, end: usize| {
            json!({"Untagged":{
                "data":{"file_id":1,"beg":{"line":line,"col":0},"end":{"line":line,"col":end}},
                "generated_from_span":null
            }})
        };
        json!({"has_errors":false, "translated":{
            "crate_name":"demo",
            "files":[
                {"id":0,"name":{"Local":"src/lib.rs"},"crate_name":"demo","contents":root},
                {"id":1,"name":{"Local":file},"crate_name":"demo","contents":format!("#[inline]\n{text}")}
            ],
            "short_names":[{"key":{"Fun":0},"value":{"Untagged":{"parent":null,"elem":{"Ident":["score",0]}}}}],
            "fun_decls":[{"def_id":0,"src":"Normal","item_meta":{
                "name":name, "is_local":true,"is_extern":false,"has_errors":false,
                "source_text":text,"span":span(2,text.len()),
                "attr_info":{"public":true,"exported":true,"rename":null,"inline":"Hint",
                             "attributes":[{"Builtin":{"Inline":["Hint",span(1,9)]}}]}
            }}]
        }})
    }

    #[test]
    fn only_one_unshadowed_glob_from_a_separate_function_module() {
        let select = |d: &Value| selected_names(d, &["crate::calc::score"]);
        let root = "mod calc; pub use calc::*;";
        let file = "src/calc.rs";
        assert_eq!(select(&external(root, file)).unwrap(), ["score"]);
        let guarded_siblings = r#"
          #[cfg(feature="std")] use std::mem;
          #[cfg(not(feature="std"))] use core::mem;
          mod calc;
          pub use calc::*;
          #[cfg(feature="simd")] mod extra;
          pub fn fallback() {}
        "#;
        assert_eq!(
            select(&external(guarded_siblings, file)).unwrap(),
            ["score"]
        );
        for suffix in [
            "fn score() {}",
            "fn r#score() {}",
            "mod calc;",
            "mod score;",
            "include!(\"other.rs\");",
            "use other::score;",
            "use other::f as score;",
            "pub use calc::*;",
            "mod other; pub use other::*;",
            "#[cfg(any())] use other::score;",
            "#[macro_use] mod other;",
        ] {
            assert!(
                select(&external(&format!("{root} {suffix}"), file)).is_err(),
                "{suffix}"
            );
        }
        for changed in [
            "mod calc; #[cfg(any())] pub use calc::*;",
            "#[cfg(test)] mod calc; pub use calc::*;",
            "mod calc; use calc::*;",
            "mod calc; pub use crate::calc::*;",
            "mod calc; pub use calc::{*};",
            "#[path=\"calc.rs\"] mod calc; pub use calc::*;",
        ] {
            assert!(select(&external(changed, file)).is_err(), "{changed}");
        }
        for extra in [
            "include!(\"other.rs\");",
            "fn r#score() {}",
            "use other::*;",
            "#[cfg(test)] fn f() {}",
        ] {
            let mut doc = external(root, file);
            let text = &mut doc["translated"]["files"][1]["contents"];
            *text = json!(format!("{} {extra}", text.as_str().unwrap()));
            assert!(select(&doc).is_err(), "{extra}");
        }
    }

    #[test]
    fn only_unique_public_modules_with_inert_crate_settings() {
        let select = |doc: &Value| selected_names(doc, &["crate::calc::score"]);
        let root = r#"#![cfg_attr(not(feature = "std"), no_std)]
            #![cfg_attr(feature = "lint", allow(clippy::pedantic))]
            #![cfg_attr(feature = "docs", feature(doc_cfg))]
            pub mod calc;"#;
        for file in ["src/calc.rs", "src/calc/mod.rs"] {
            assert_eq!(select(&external(root, file)).unwrap(), ["score"]);
        }
        let mut doc = external(root, "src/calc.rs");
        doc["translated"]["files"]
            .as_array_mut()
            .unwrap()
            .push(json!({"name":{"Local":"src/calc/mod.rs"}}));
        assert!(select(&doc).is_err());
        for root in [
            r#"#![cfg_attr(feature = "lint", cfg(false))] pub mod calc;"#,
            r#"#[cfg_attr(feature = "calc", path = "calc.rs")] pub mod calc;"#,
            r#"#[cfg(feature = "other")] pub mod calc;"#,
            r#"#[cfg(feature = "calc")] #[path="calc.rs"] pub mod calc;"#,
            r#"#[cfg(feature = "calc")] pub mod calc; mod calc;"#,
            r#"#[cfg(feature = "calc")] pub mod calc; mod r#calc;"#,
            r#"#[cfg(feature = "calc")] pub mod calc; include!("other.rs");"#,
            r#"#[cfg(feature = "calc")] mod calc; pub use calc::score;"#,
            r#"mod calc; #[cfg(feature = "calc")] pub use calc::score;"#,
            "#[cfg(any())] pub mod calc;",
        ] {
            assert!(select(&external(root, "src/calc.rs")).is_err(), "{root}");
        }
    }

    #[test]
    fn feature_guard_needs_matching_extracted_definition_and_inline_hint() {
        let doc = external(r#"#[cfg(feature = "calc")] pub mod calc;"#, "src/calc.rs");
        let select = |d: &Value| selected_names(d, &["crate::calc::score"]);
        assert_eq!(select(&doc).unwrap(), ["score"]);
        for (key, value) in [
            ("/attr_info/public", json!(false)),
            ("/attr_info/exported", json!(false)),
            ("/attr_info/inline", json!("Always")),
            ("/attr_info/attributes", json!([])),
            (
                "/attr_info/attributes/0/Builtin/Inline/1/Untagged/data/file_id",
                json!(0),
            ),
            ("/span/Untagged/data/file_id", json!(0)),
            ("/source_text", json!("pub fn other() {}")),
        ] {
            let mut changed = doc.clone();
            let meta = &mut changed["translated"]["fun_decls"][0]["item_meta"];
            *meta.pointer_mut(key).unwrap() = value;
            assert!(select(&changed).is_err(), "{key}");
        }
    }

    #[test]
    fn conditional_settings_are_inert_only_at_the_crate_root() {
        let select = |d: &Value| selected_names(d, &["crate::calc::score"]);
        let settings = r#"
            #![no_std]
            #![cfg_attr(not(any(test, feature = "std")), no_std)]
            #![cfg_attr(feature = "unstable", feature(portable_simd), feature(inline_const))]
            #![cfg_attr(docsrs, feature(doc_cfg))]
            #![cfg_attr(test, deny(warnings))]
        "#;
        let file = "src/calc.rs";
        let doc = |items: &str| external(&format!("{settings} {items}"), file);
        assert_eq!(select(&doc("pub mod calc;")).unwrap(), ["score"]);
        for changed in [
            "#![no_std()] pub mod calc;",
            "#![cfg_attr(test, deny(warnings), cfg(false))] pub mod calc;",
            "#![cfg_attr(test, no_std, path=\"calc.rs\")] pub mod calc;",
            "#![cfg_attr(docsrs, cfg_attr(test,no_std))] pub mod calc;",
            "#![cfg_attr(test, proc_macro)] pub mod calc;",
            "#![cfg_attr(other, no_std)] pub mod calc;",
            "#![cfg_attr(not(any(test, unknown)), no_std)] pub mod calc;",
            "#[no_std] pub mod calc;",
            "#[must_use] pub mod calc;",
            "#[cfg_attr(test, deny(warnings))] pub mod calc;",
            "mod calc; #[cfg_attr(test, deny(warnings))] pub use calc::score;",
            "#[cfg(feature=\"calc\")] pub mod calc; call!();",
        ] {
            assert!(select(&doc(changed)).is_err(), "{changed}");
        }
    }

    #[test]
    fn always_inline_needs_both_witnesses_and_exact_span() {
        let select = |d: &Value| selected_names(d, &["crate::calc::score"]);
        let mut doc = external("pub mod calc;", "src/calc.rs");
        let f = &mut doc["translated"]["fun_decls"][0]["item_meta"];
        let attrs = &mut f["attr_info"];
        attrs["inline"] = json!("Always");
        let recorded = &mut attrs["attributes"][0]["Builtin"]["Inline"];
        recorded[0] = json!("Always");
        recorded[1]["Untagged"]["data"]["end"]["col"] = json!(17);
        let data = &mut f["span"]["Untagged"]["data"];
        data["beg"]["line"] = json!(3);
        data["end"]["line"] = json!(3);
        let mut define = |attrs: &str| {
            doc["translated"]["files"][1]["contents"] =
                json!(format!("{attrs}\npub fn score() {{}}"));
            doc.clone()
        };
        let valid = define("#[inline(always)]\n#[must_use]");
        assert_eq!(select(&valid).unwrap(), ["score"]);
        for attrs in [
            "#[inline(always)]\n#[must_use = \"explain\"]",
            "#[inline(always)]\n#[must_use] #[must_use]",
            "#[inline(always)]\n#[inline]",
            "#[inline(never)]\n#[must_use]",
            "#[inline[always]]\n#[must_use]",
            "#[inline(always)]\n#[cfg_attr(test, must_use)]",
            "#[inline(always)]\n#[no_std]",
            "#[inline(always)]\n#[cfg(any())]",
            "#[inline(always)]\n#[other::must_use]",
            " #[inline(always)]\n#[must_use]",
        ] {
            assert!(select(&define(attrs)).is_err(), "{attrs}");
        }
        for (key, value) in [
            ("/inline", json!("Hint")),
            ("/attributes", json!([])),
            ("/attributes/0/Builtin/Inline/0", json!("Hint")),
            (
                "/attributes/0/Builtin/Inline/1/Untagged/data/beg/line",
                json!(2),
            ),
            (
                "/attributes/0/Builtin/Inline/1/Untagged/generated_from_span",
                json!({}),
            ),
        ] {
            let mut changed = valid.clone();
            let attrs = &mut changed["translated"]["fun_decls"][0]["item_meta"]["attr_info"];
            *attrs.pointer_mut(key).unwrap() = value;
            assert!(select(&changed).is_err(), "{key}");
        }
        let mut changed = valid;
        let attrs = &mut changed["translated"]["fun_decls"][0]["item_meta"]["attr_info"];
        let entries = attrs["attributes"].as_array_mut().unwrap();
        entries.push(entries[0].clone());
        assert!(select(&changed).is_err());
    }

    #[test]
    fn guarded_modules_with_possible_macro_fallback_need_live_compiler_evidence() {
        let root = r#"
            #[cfg(feature="calc")] pub mod calc;
            #[cfg(not(feature="calc"))]
            macro_rules! hidden { () => { mod calc; pub use calc::score as public_alias; } }
            #[cfg(not(feature="calc"))] hidden!();
        "#;
        let doc = external(root, "src/calc.rs");
        let paths = ["crate::calc::score"];
        let (names, needs) = super::requirements(&doc, &paths).unwrap();
        assert_eq!(names, ["score"]);
        assert_eq!(needs, super::Features::from(["calc".to_owned()]));
        assert!(selected_names(&doc, &paths).is_err());
        let raw = super::Input::raw(serde_json::to_vec(&doc).unwrap());
        assert!(raw.verify("demo", &[(0, "calc", "score")]).is_err());
        for change in [
            root.replace("pub mod calc;", "mod calc;"),
            root.replace("pub mod calc;", "pub mod calc; mod r#calc;"),
            root.replace("pub mod calc;", "#[cfg(any())] pub mod calc;"),
            root.replace("feature=\"calc\"", "feature=\"other\""),
        ] {
            assert!(super::requirements(&external(&change, "src/calc.rs"), &paths).is_err());
        }
    }
}
