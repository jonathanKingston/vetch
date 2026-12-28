use super::*;
use crate::llbc_unit::{PrivateDependencies, lower_configured};
use std::fs;

#[test]
#[ignore = "requires the unchanged full TodoMVC Charon artifact and browser imports"]
fn unchanged_todo_direct_event_arms_resolve_from_original_edges() {
    let input = std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap();
    let bindings = std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap();
    let bytes = fs::read(input).unwrap();
    let binding_bytes = fs::read(bindings).unwrap();
    let mut raw: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    for rename in [false, true] {
        if rename {
            for id in [101, 102, 103, 104, 105, 106, 107, 108] {
                raw["translated"]["fun_decls"][id]["Ok"]["item_meta"]["name"]["Untagged"]["elem"]
                    ["Ident"][0] = serde_json::Value::String(format!("discovered_by_edge_{id}"));
            }
        }
        let source: l::Source = serde_json::from_value(raw.clone()).unwrap();
        let approved = llbc_host_capabilities::resolve(&source, &binding_bytes).unwrap();
        let lowered = lower_configured(
            &source,
            &["mount".into()],
            source.translated.pointer_width().unwrap(),
            &approved,
            true,
            None,
            PrivateDependencies::default(),
        )
        .unwrap();
        let root = source.translated.fun_decls[110].as_ref().unwrap();
        let parent = super::super::check(&source, root, &lowered.records, &approved).unwrap();
        let apply = parent.apply_declaration;
        let required = parent.header.required.declaration;
        let arms = check(
            &source,
            &parent.dispatch,
            &lowered.records,
            &approved,
            apply,
            required,
        )
        .unwrap();
        assert_eq!(
            [
                (
                    arms.submit.tag,
                    arms.submit.declaration,
                    arms.submit.literal
                ),
                (
                    arms.change.tag,
                    arms.change.declaration,
                    arms.change.literal
                ),
                (arms.click.tag, arms.click.declaration, arms.click.literal),
                (arms.begin.tag, arms.begin.declaration, arms.begin.literal),
                (
                    arms.finish.tag,
                    arms.finish.declaration,
                    arms.finish.literal
                ),
                (
                    arms.keyboard.tag,
                    arms.keyboard.declaration,
                    arms.keyboard.literal
                ),
            ],
            [
                (0, 103, None),
                (1, 104, None),
                (2, 105, None),
                (3, 106, None),
                (4, 107, Some(true)),
                (5, 108, None)
            ]
        );
        assert_eq!(
            (
                arms.helpers.closest,
                arms.helpers.matches,
                arms.helpers.target_id,
                arms.helpers.id
            ),
            (73, 102, 101, 64)
        );
        let mutation = &arms.mutations;
        assert_eq!(
            [
                mutation.set_all_declaration,
                mutation.clear_declaration,
                mutation.id_change.function,
                mutation.toggle.function,
                mutation.remove.function,
                mutation.model_title.editor,
                mutation.model_title.remove,
            ],
            [121, 122, 115, 116, 117, 120, 117]
        );
        assert_eq!(
            [
                mutation.set_all.vector_field,
                mutation.clear.vector_field,
                mutation.id_change.vector_field,
                arms.submit.checked.source.append.vector_field
            ],
            [0, 0, 0, 0]
        );
        assert_eq!(arms.ordinary_hosts, [29, 40, 42, 44, 45, 47, 48, 50].into());
        let _ = (
            arms.change.checked,
            arms.click.checked,
            arms.begin.checked,
            arms.finish.checked,
            arms.keyboard.checked,
        );
        if rename {
            continue;
        }
        assert!(
            check(
                &source,
                &parent.dispatch,
                &lowered.records,
                &approved,
                apply,
                73
            )
            .is_err()
        );
        assert!(
            check(
                &source,
                &parent.dispatch,
                &lowered.records,
                &approved,
                102,
                required
            )
            .is_err()
        );
        let mut forged = direct_arms::check(&source, root).unwrap();
        forged.direct.get_mut(&3).unwrap().literal = Some(true);
        assert!(
            check(
                &source,
                &forged,
                &lowered.records,
                &approved,
                apply,
                required
            )
            .is_err()
        );
        let missing: Vec<_> = approved
            .into_iter()
            .filter(|host| host.declaration != 42)
            .collect();
        assert!(
            check(
                &source,
                &parent.dispatch,
                &lowered.records,
                &missing,
                apply,
                required
            )
            .is_err()
        );
    }
}
