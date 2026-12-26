//! Additional visibility evidence for flat JS exports from one Rust module
//! below the crate root. Consume only the source bundled in the LLBC file.
//! No path in the input is opened. Charon's exported bit alone does not
//! distinguish a same-name re-export from a rename.
use proc_macro2::LineColumn;
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::Path};
use syn::{Attribute, Expr, Item, ItemMod, Lit, Meta, UseTree, Visibility, spanned::Spanned};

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

fn exported(items: &[Item], module: &str, name: &str) -> bool {
    let same = |leaf: &UseTree| matches!(leaf, UseTree::Name(n) if n.ident == name);
    items.iter().any(|item| {
        let Item::Use(item) = item else { return false };
        let UseTree::Path(path) = &item.tree else {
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
    if !ast.attrs.iter().all(inert) {
        return Err(REFUSED);
    }
    Ok(SourceFile {
        id,
        path,
        contents,
        ast,
    })
}

fn module_path(root: &str, item: &ItemMod) -> Check<String> {
    let mut path = None;
    for attr in &item.attrs {
        if inert(attr) {
            continue;
        }
        let Meta::NameValue(kv) = &attr.meta else {
            return Err(REFUSED);
        };
        let Expr::Lit(expr) = &kv.value else {
            return Err(REFUSED);
        };
        let Lit::Str(literal) = &expr.lit else {
            return Err(REFUSED);
        };
        if !kv.path.is_ident("path") || path.replace(literal.value()).is_some() {
            return Err(REFUSED);
        }
    }
    let relative = path.unwrap_or_else(|| format!("{}.rs", item.ident));
    let path = Path::new(root).parent().ok_or(REFUSED)?.join(relative);
    path.into_os_string().into_string().map_err(|_| REFUSED)
}

fn point(p: LineColumn) -> Value {
    json!({"line": p.line, "col": p.column})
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
    let location = json!({"Untagged": {
        "data":{"file_id":file.id, "beg":point(start.start()), "end":point(end.end())},
        "generated_from_span":null
    }});
    if !matches!(def.vis, Visibility::Public(_))
        || !def.attrs.iter().all(inert)
        || meta["span"] != location
        || meta["source_text"] != text
    {
        return Err(REFUSED);
    }
    Ok(())
}

/// The caller already checked locality, visibility, normal bodies, path
/// disambiguators and unique names. Check the full path in its indexed slot,
/// the independently indexed short name and the public Rust definition.
pub fn verify(input: &[u8], owner: &str, selected: &[(usize, &str, &str)]) -> Check<()> {
    let document: crate::llbc::wire::File = serde_json::from_slice(input).map_err(|_| REFUSED)?;
    let krate = &document.translated;
    let files = krate["files"].as_array().ok_or(REFUSED)?;
    let names = krate["short_names"].as_array().ok_or(REFUSED)?;
    let root = source(files, owner, 0)?;
    let mut modules = BTreeMap::new();
    for &(index, module, name) in selected {
        let decl = &krate["fun_decls"][index];
        let meta = &decl["item_meta"];
        let key = json!({"Fun":index});
        let item = unique(names.iter().filter(|n| n["key"] == key))?;
        if item["value"] != json!({"Untagged":{"parent":null,"elem":{"Ident":[name,0]}}})
            || meta["name"]
                != json!([{"Ident":[owner,0]}, {"Ident":[module,0]}, {"Ident":[name,0]}])
            || decl["def_id"] != index
            || meta["attr_info"]["exported"] != true
            || meta["attr_info"].get("rename") != Some(&Value::Null)
            || meta["has_errors"] != false
        {
            return Err(REFUSED);
        }
        let item = unique(root.ast.items.iter().filter_map(|item| match item {
            Item::Mod(m) if m.ident == module => Some(m),
            _ => None,
        }))?;
        if !matches!(item.vis, Visibility::Public(_)) && !exported(&root.ast.items, module, name) {
            return Err(REFUSED);
        }
        if let Some((_, items)) = &item.content {
            if !item.attrs.iter().all(inert) {
                return Err(REFUSED);
            }
            function(items, &root, name, meta)?;
        } else {
            let path = module_path(root.path, item)?;
            let id = unique(
                files
                    .iter()
                    .enumerate()
                    .filter_map(|(i, f)| (f["name"]["Local"] == path).then_some(i)),
            )?;
            let file = match modules.entry(id) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    e.insert(source(files, owner, id)?)
                }
            };
            function(&file.ast.items, file, name, meta)?;
        }
    }
    Ok(())
}
