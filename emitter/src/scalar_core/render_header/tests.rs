use super::*;
use crate::scalar_core::{optional_drops, owned_text, vectors};
use std::{fs, path::PathBuf};

fn named<'s>(source: &'s l::Source, name: &str) -> &'s l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

fn load() -> (Value, Vec<u8>) {
    let source = PathBuf::from(std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap());
    let bindings = PathBuf::from(std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap());
    (
        serde_json::from_slice(&fs::read(source).unwrap()).unwrap(),
        fs::read(bindings).unwrap(),
    )
}

fn check_input(data: &Value, bindings: &[u8], inspect: impl FnOnce(Header<'_>)) -> Result<()> {
    with_header(data, bindings, |_, _, _, header, _| {
        inspect(header);
        Ok(())
    })
}

fn with_header<F>(data: &Value, bindings: &[u8], inspect: F) -> Result<()>
where
    F: for<'s> FnOnce(
        &'s l::Source,
        &'s l::Declaration,
        &LiveView<'s>,
        Header<'s>,
        &RecordContext<'s>,
    ) -> Result<()>,
{
    let source: l::Source =
        serde_json::from_value(data.clone()).map_err(|error| error.to_string())?;
    let host_source = serde_json::from_value(data.clone()).map_err(|error| error.to_string())?;
    let resolved = llbc_emit_js::llbc_host_capabilities::resolve(&host_source, bindings)?;
    let find = |symbol| {
        resolved
            .iter()
            .find(|entry| entry.symbol == symbol)
            .map(|entry| entry.declaration)
            .ok_or("missing authorized host role")
    };
    let hosts = Hosts {
        query: find("dom_query")?,
        hidden: find("dom_hidden")?,
        checked: find("dom_set_checked")?,
        number_text: find("dom_number_text")?,
        text: find("dom_text")?,
        set_attribute: find("dom_attribute")?,
        first_child: find("dom_first_child")?,
    };
    let option = l::option_schema::identify(&source)?;
    let records = RecordContext {
        host_regions: resolved
            .iter()
            .map(|authority| (authority.declaration, authority.readonly_regions))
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
    let view =
        super::super::vectors::bounded_map::live_view::certify(&source, named(&source, "view"))?;
    let render = named(&source, "render");
    let header = check(&source, render, &view, &records, &hosts)?;
    inspect(&source, render, &view, header, &records)
}

#[test]
#[ignore = "requires the retained unchanged TodoMVC source and authorized bindings"]
fn render_header_unchanged_order_and_raw_filter_fallback() {
    let (input, bindings) = load();
    check_input(&input, &bindings, |header| {
        assert_eq!(
            header.view,
            Site {
                statement: 4381,
                declaration: 124
            }
        );
        assert_eq!(
            header.hidden.each_ref().map(|target| (
                target.selector,
                target.lookup.statement,
                target.call.statement,
                target.host
            )),
            [
                ("#main", 4411, 4429, 41),
                ("#footer", 4456, 4474, 41),
                (".clear-completed", 4501, 4525, 41)
            ]
        );
        assert_eq!(
            [
                (&header.toggle, ".toggle-all"),
                (&header.number, ".todo-count strong"),
                (&header.suffix, ".todo-count span"),
                (&header.list, ".todo-list")
            ]
            .map(|(target, selector)| (
                target.selector == selector,
                target.lookup.statement,
                target.call.statement,
                target.host
            )),
            [
                (true, 4552, 4580, 43),
                (true, 4607, 4625, 32),
                (true, 4671, 4689, 31),
                (true, 4733, 4753, 35)
            ]
        );
        assert_eq!(
            (header.singular, header.plural),
            (" item left", " items left")
        );
        assert_eq!(
            header.required,
            Required {
                declaration: 128,
                query_wrapper: 21,
                query_host: 27,
                optional_helper: 20,
                missing_message: "Missing TodoMVC element"
            }
        );
        assert_eq!(
            header.filters.call,
            Site {
                statement: 4711,
                declaration: 136
            }
        );
        assert_eq!(
            header
                .filters
                .arms
                .each_ref()
                .map(|arm| (arm.tag, arm.selector, arm.call.statement)),
            [
                (0, "a[href='#/']", 4324),
                (1, "a[href='#/active']", 4340),
                (2, "a[href='#/completed']", 4356)
            ]
        );
        assert_eq!(
            header.filters.selected,
            [("class", "selected"), ("aria-current", "page")]
        );
        assert_eq!(
            header.filters.unselected,
            [("class", ""), ("aria-current", "false")]
        );
        assert_eq!(
            header.filters.required,
            Site {
                statement: 4178,
                declaration: 128
            }
        );
        assert_eq!(
            [
                header.page_local,
                header.list_local,
                header.child_local,
                header.cursor_local,
                header.row_loop_site,
                header.element
            ],
            [3, 53, 56, 58, 4876, 6]
        );
    })
    .unwrap();
}

fn function(input: &mut Value, id: l::Id) -> &mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|decl| decl["def_id"] == id)
        .unwrap()
}

#[test]
#[ignore = "requires the exact retained TodoMVC source for hostile controls"]
fn render_header_refuses_reordered_or_forged_observations() {
    let (input, bindings) = load();
    for (def, path, replacement) in [
        (
            137,
            "/10/kind/Assign/1/Use/0/Copy/0/kind/Projection/1/Field/1",
            json!(1),
        ),
        (137, "/26/kind/Call/call/func/Regular/kind/Fun", json!(67)),
        (137, "/64/kind/Assign/1/Use/0/Copy/1", Value::Null),
        (137, "/87/kind/Switch/data/fallback", json!(1)),
        (
            137,
            "/118/kind/Switch/branches/0/statements/1/kind/Assign/1/Ref/ptr_metadata",
            Value::Null,
        ),
        (137, "/141/kind/Assign/1/Use/0/Copy/1", Value::Null),
        (
            137,
            "/157/kind/Call/on_unwind/statements/0/kind/Drop/fn_ptr/kind/Fun",
            json!(200),
        ),
        (
            137,
            "/157/kind/Call/on_unwind/statements/0/kind/Drop/on_unwind/statements/3/kind/UnwindTerminate/1/id",
            json!(0),
        ),
        (137, "/156/kind/Assign/1/Ref/kind", json!("Mut")),
        (136, "/10/kind/Switch/data/fallback", json!(0)),
        (136, "/10/kind/Switch/data/branches/1/1", json!(0)),
        (136, "/17/kind/Assign/1/Use/0/Copy/0/kind/Local", json!(3)),
        (135, "/21/kind/Call/call/func/Regular/kind/Fun", json!(55)),
        (128, "/11/kind/Panic/call/func/Regular/kind/Fun", json!(21)),
        (
            21,
            "/4/kind/Call/call/args/0/Const/Untagged/kind/Integer/Unsigned/1",
            json!("1"),
        ),
    ] {
        let mut forged = input.clone();
        let function = function(&mut forged, def);
        *function
            .pointer_mut(&format!("/body/Structured/body/statements{path}"))
            .unwrap() = replacement;
        let rejection = check_input(&forged, &bindings, |_| {});
        assert!(
            rejection.is_err(),
            "unexpectedly admitted def {def}: {path}"
        );
    }

    let mut forged = input.clone();
    let calls = function(&mut forged, 137)
        .pointer_mut("/body/Structured/body/statements")
        .unwrap()
        .as_array_mut()
        .unwrap();
    calls.swap(21, 39);
    assert!(check_input(&forged, &bindings, |_| {}).is_err());
}

#[test]
#[ignore = "requires the retained unchanged TodoMVC source and authorized bindings"]
fn unchanged_render_tail_preserves_editing_and_cursor_sites() {
    let (input, bindings) = load();
    let run = |data: &Value| {
        with_header(data, &bindings, |source, render, view, header, records| {
            let observed = tail::check(source, render, view, &header, records)?;
            assert_eq!((observed.row, observed.id_field), (19, 0));
            assert_eq!(
                (
                    observed.editing_match,
                    observed.editing_payload,
                    observed.advance
                ),
                (4833, 4823, 4867)
            );
            assert_eq!(
                observed.reconcile,
                Site {
                    statement: 4859,
                    declaration: 133
                }
            );
            assert_eq!(
                observed.finish,
                Site {
                    statement: 4900,
                    declaration: 134
                }
            );
            Ok(())
        })
    };
    run(&input).unwrap();
    let tail = "/translated/fun_decls/137/Ok/body/Structured/body/statements";
    let traversal = format!("{tail}/163/kind/Loop/statements");
    for (path, replacement) in [
        (
            format!("{traversal}/31/kind/Switch/data/fallback"),
            json!(0),
        ),
        (
            format!("{traversal}/52/kind/Assign/1/BinaryOp/0/Add"),
            json!("Wrap"),
        ),
        (
            format!("{traversal}/44/kind/Call/call/func/Regular/kind/Fun"),
            json!(134),
        ),
        (
            format!("{tail}/170/kind/Call/call/func/Regular/kind/Fun"),
            json!(133),
        ),
    ] {
        let mut changed = input.clone();
        *changed.pointer_mut(&path).unwrap() = replacement;
        assert!(run(&changed).is_err(), "{path}");
    }
}
