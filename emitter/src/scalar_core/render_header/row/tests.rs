use super::*;
use crate::scalar_core::{optional_drops, owned_text, vectors};
use std::fs;

pub(super) fn load() -> (Value, Vec<u8>) {
    let source = fs::read(std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap()).unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap()).unwrap();
    (serde_json::from_slice(&source).unwrap(), bindings)
}

pub(super) fn named<'s>(source: &'s l::Source, name: &str) -> &'s l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

pub(super) fn check_input(
    input: &Value,
    bindings: &[u8],
    inspect: impl for<'s> FnOnce(
        &'s l::Source,
        &LiveView<'s>,
        &Header<'s>,
        &RecordContext<'s>,
        &Authorities<'_>,
        Producers<'s>,
    ) -> Result<()>,
) -> Result<()> {
    let source: l::Source = serde_json::from_value(input.clone()).map_err(|err| err.to_string())?;
    let host_source = serde_json::from_value(input.clone()).map_err(|err| err.to_string())?;
    let resolved = llbc_emit_js::llbc_host_capabilities::resolve(&host_source, bindings)?;
    let host = |symbol| {
        resolved
            .iter()
            .find(|entry| entry.symbol == symbol)
            .map(|entry| entry.declaration)
            .ok_or("missing authorized row fixture host")
    };
    let host_header = Hosts {
        query: host("dom_query")?,
        hidden: host("dom_hidden")?,
        checked: host("dom_set_checked")?,
        number_text: host("dom_number_text")?,
        text: host("dom_text")?,
        set_attribute: host("dom_attribute")?,
        first_child: host("dom_first_child")?,
    };
    let authorities = Authorities {
        header: &host_header,
        create: host("dom_create")?,
        set_id: host("dom_id")?,
        set_markup: host("dom_html")?,
        set_value: host("dom_set_value")?,
        focus: host("dom_focus")?,
        item_id: host("dom_get_id")?,
        append: host("dom_append")?,
        insert_before: host("dom_insert_before")?,
        next: host("dom_next_sibling")?,
        remove: host("dom_remove")?,
    };
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        host_regions: resolved
            .iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        shared_profile: Some(source.translated.pointer_width()?),
        enums: Enums::identify(&source),
        owned_text: owned_text::Intrinsics::identify(&source)?,
        vectors: vectors::Intrinsics::identify(&source)?,
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(&source, option)?,
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    let view = vectors::bounded_map::live_view::certify(&source, named(&source, "view"))?;
    let header = super::super::check(
        &source,
        named(&source, "render"),
        &view,
        &records,
        &host_header,
    )?;
    let checked = producers(
        &source,
        [named(&source, "new_row"), named(&source, "update_row")],
        &view,
        &header,
        &records,
        &authorities,
    )?;
    inspect(&source, &view, &header, &records, &authorities, checked)
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC and the authorized original checked bindings"]
fn original_row_producers_keep_literals_reads_and_checked_hosts() {
    let (input, bindings) = load();
    check_input(&input, &bindings, |_, _, _, _, _, checked| {
        let new = checked.new;
        assert_eq!((new.declaration, new.element, new.tag), (131, 6, "li"));
        assert_eq!(
            new.markup,
            r#"
<div class="view">
  <input class="toggle" type="checkbox">
  <label></label>
  <button class="destroy" type="button" aria-label="Delete todo"></button>
</div>
<input class="edit" aria-label="Edit todo" autocomplete="off">
"#
        );
        assert_eq!(
            [new.create, new.set_id, new.set_markup].map(|effect| (
                effect.site.statement,
                effect.site.declaration,
                effect.host
            )),
            [(3637, 22, 28), (3648, 63, 39), (3659, 54, 30)]
        );
        let update = checked.update;
        assert_eq!(
            (
                update.declaration,
                update.task,
                update.done_field,
                update.title_field
            ),
            (132, 19, 1, 2)
        );
        assert_eq!(
            update.classes,
            [["completed editing", "editing"], ["completed", ""]]
        );
        assert_eq!(update.class_read_sites, [3671, 3686]);
        assert_eq!(
            (update.class_key, update.label_key),
            ("class", "aria-label")
        );
        assert_eq!(
            (
                update.title_read,
                update.title_view.statement,
                update.title_view.declaration,
                update.checked_read
            ),
            (3726, 3731, 143, 3755)
        );
        assert_eq!(
            [update.toggle, update.label, update.edit].map(|child| (
                child.selector,
                child.site.statement,
                child.site.declaration
            )),
            [
                (".toggle", 3746, 129),
                ("label", 3798, 129),
                (".edit", 3839, 129)
            ]
        );
        assert_eq!(
            [
                update.class,
                update.checked,
                update.label_attribute,
                update.label_text,
                update.edit_value,
                update.focus
            ]
            .map(|effect| (
                effect.site.statement,
                effect.site.declaration,
                effect.host
            )),
            [
                (3718, 62, 38),
                (3760, 67, 43),
                (3778, 62, 38),
                (3808, 55, 31),
                (3853, 69, 45),
                (3864, 70, 46)
            ]
        );
        assert_eq!(
            (
                update.child.declaration,
                update.child.query_wrapper,
                update.child.query_host,
                update.child.optional_helper,
                update.child.missing_message
            ),
            (129, 53, 27, 20, "Missing TodoMVC child")
        );
        Ok(())
    })
    .unwrap();
}

pub(super) fn function(input: &mut Value, id: l::Id) -> &mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

#[test]
#[ignore = "requires frozen TodoMVC LLBC to test hostile row producer metadata"]
fn row_producers_refuse_altered_field_order_arms_hosts_and_cleanup() {
    let (input, bindings) = load();
    for (def, path, replacement) in [
        (131, "/6/kind/Call/call/func/Regular/kind/Fun", json!(28)),
        (
            131,
            "/15/kind/Call/on_unwind/statements/1/kind/StorageDead",
            json!(1),
        ),
        (131, "/23/kind/Assign/1/Ref/ptr_metadata", Value::Null),
        (132, "/4/kind/Switch/data/fallback", json!(1)),
        (132, "/16/kind/Call/call/func/Regular/kind/Fun", json!(55)),
        (
            132,
            "/24/kind/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(1),
        ),
        (132, "/25/kind/Call/call/func/Regular/kind/Fun", json!(55)),
        (132, "/44/kind/Assign/1/Use/0/Copy/1", Value::Null),
        (
            132,
            "/58/kind/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (132, "/112/kind/Call/call/func/Regular/kind/Fun", json!(67)),
        (129, "/6/kind/Call/call/func/Regular/kind/Fun", json!(21)),
        (129, "/14/kind/Panic/call/func/Regular/kind/Fun", json!(21)),
        (53, "/6/kind/Call/call/func/Regular/kind/Fun", json!(31)),
    ] {
        let mut mutation = input.clone();
        *function(&mut mutation, def)
            .pointer_mut(&format!("/body/Structured/body/statements{path}"))
            .unwrap() = replacement;
        assert!(
            check_input(&mutation, &bindings, |_, _, _, _, _, _| Ok(())).is_err(),
            "accepted changed source def {def}{path}"
        );
    }
    let mut mutation = input.clone();
    function(&mut mutation, 132)
        .pointer_mut("/body/Structured/body/statements")
        .unwrap()
        .as_array_mut()
        .unwrap()
        .swap(25, 35);
    assert!(check_input(&mutation, &bindings, |_, _, _, _, _, _| Ok(())).is_err());
}
