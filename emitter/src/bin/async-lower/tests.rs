use super::*;

const NOAWAIT: &str = include_str!("../../../../examples/async-proof-spike/noawait.rs");
const READY: &str = include_str!("../../../../examples/async-proof-spike/ready.rs");
const PASSIVE: &str = include_str!("../../../../examples/async-proof-spike/pending.rs");
const WAKE: &str = include_str!("../../../../examples/async-proof-spike/wake_once.rs");
const NEVER: &str = include_str!("../../../../examples/async-proof-spike/suspended.rs");
const CONTROLLED: &str = include_str!("../../../../examples/async-proof-spike/controlled.rs");
const SEQUENCE: &str = include_str!("../../../../examples/async-proof-spike/sequence.rs");

// A mutation must exercise the frontend's checks, not just break parsing.
fn refused(source: &str) {
    let Err(reason) = lower(source) else {
        panic!("accepted unsupported source:\n{source}");
    };
    assert!(
        !reason.starts_with("async Rust syntax:"),
        "{reason}\n{source}"
    );
}

fn reject_edits(original: &str, edits: &[(&str, &str)]) {
    for (before, after) in edits {
        let source = original.replacen(before, after, 1);
        assert_ne!(source, original, "trivial edit of {before}");
        refused(&source);
    }
}

fn exports(model: &str) -> Vec<String> {
    syn::parse_file(model)
        .unwrap()
        .items
        .into_iter()
        .map(|item| {
            let Item::Fn(f) = item else {
                panic!("non-function in lowered model")
            };
            assert!(f.sig.asyncness.is_none());
            assert!(matches!(f.vis, syn::Visibility::Public(_)));
            f.sig.ident.to_string()
        })
        .collect()
}

#[test]
fn fixture_plans_and_export_sets() {
    for (source, name, input, kind) in [
        (NOAWAIT, "add", Some("x"), "noawait"),
        (READY, "awaiting", Some("x"), "ready"),
        (PASSIVE, "with_pending", Some("value"), "pending_once"),
        (WAKE, "with_wake", Some("value"), "wake_once"),
        (NEVER, "suspended", None, "never"),
        (CONTROLLED, "controlled", Some("receiver"), "controlled"),
    ] {
        let (model, plan) = lower(source).unwrap();
        let plus_one = json!([{"op":"wrapping_add", "operand":1}]);
        let mut task = json!({"name":name,"input":input,"kind":kind,"ops":[]});
        let mut names = vec![];
        if kind == "ready" {
            task["await_after"] = json!(0);
            names.push("sync_add".to_owned());
            assert_eq!(plan["synchronous_ops"], json!({"sync_add":plus_one}));
        } else {
            assert_eq!(plan["synchronous_ops"], json!({}));
        }
        assert_eq!(plan["synchronous"], json!(names));
        if input.is_some() {
            names.push(name.to_owned());
            task["ops"] = plus_one;
        }
        names.extend([format!("{name}_step"), format!("{name}_wake")]);
        if kind == "controlled" {
            names.push(format!("{name}_register"));
        }
        assert_eq!(plan["tasks"], json!([task]));
        assert_eq!(plan["source_sha256"], sha256_hex(source));
        assert_eq!(exports(&model), names);
    }
}

#[test]
fn two_receivers_keep_order_and_independent_values() {
    let (model, plan) = lower(SEQUENCE).unwrap();
    assert_eq!(
        exports(&model),
        [
            "sequence",
            "sequence_step",
            "sequence_wake",
            "sequence_register"
        ]
    );
    assert_eq!(
        plan["tasks"],
        json!([{"name":"sequence","input":["first","second"],
        "kind":"sequence","combine":"wrapping_add","ops":[]}])
    );
    let renamed = SEQUENCE
        .replace("sequence(", "delta(")
        .replace("saved", "first")
        .replace("next", "second")
        .replace("wrapping_add", "wrapping_sub");
    let (model, plan) = lower(&format!(
        "{renamed}\npub async fn wait(r: Receiver) -> u32 {{r.await}}"
    ))
    .unwrap();
    assert!(model.contains("first.wrapping_sub(second)"));
    assert_eq!(plan["tasks"][0]["combine"], "wrapping_sub");
    assert_eq!(plan["tasks"][1]["kind"], "controlled");
    reject_edits(
        SEQUENCE,
        &[
            ("first.await", "second.await"),
            ("second.await", "first.await"),
            ("saved.wrapping_add(next)", "next.wrapping_add(saved)"),
            ("wrapping_add", "wrapping_mul"),
            ("wrapping_add(next)", "wrapping_add(saved)"),
            ("let next", "let saved"),
            ("let saved", "let second"),
            ("let next", "let mut next"),
            ("let next", "#[cfg(test)] let next"),
            ("let saved", "drop(second); let saved"),
            ("second: Receiver", "second: &Receiver"),
            ("second: Receiver", "first: Receiver"),
            ("-> u32", "-> bool"),
            ("pub async fn", "pub fn"),
        ],
    );
}

#[test]
fn ready_and_noawait_stay_lazy() {
    let source = "pub async fn f(i:u32)->u32 { ::core::future::ready((i.wrapping_mul(2))).await.wrapping_add(0xff) }
                  pub async fn g(y:u32)->u32 { y.wrapping_sub(0xffff_ffffu32) }";
    let (model, plan) = lower(source).unwrap();
    assert_eq!(
        plan["tasks"],
        json!([
            {"name":"f","input":"i","kind":"ready","await_after":1,
             "ops":[{"op":"wrapping_mul","operand":2},{"op":"wrapping_add","operand":255}]},
            {"name":"g","input":"y","kind":"noawait",
             "ops":[{"op":"wrapping_sub","operand":u32::MAX}]},
        ])
    );
    assert!(model.contains("x.wrapping_mul(2).wrapping_add(255)"));
    assert!(model.contains("if event == 2 { 3 }"));
    let after = source.replace(
        "ready((i.wrapping_mul(2))).await",
        "ready(i).await.wrapping_mul(2)",
    );
    let (other, report) = lower(&after).unwrap();
    assert_eq!(model, other);
    assert_eq!(report["tasks"][0]["await_after"], 0);
}

#[test]
fn let_await_preserves_the_protocol_and_operand_order() {
    for (direct, expr, name) in [
        (CONTROLLED, "receiver.await", "reply"),
        (
            "pub async fn offset(x: u32) -> u32 {
                core::future::ready(x.wrapping_add(1)).await.wrapping_mul(3)
            }",
            "core::future::ready(x.wrapping_add(1)).await",
            "x",
        ),
    ] {
        let bound = direct.replace(expr, &format!("let {name} = {expr}; {name}"));
        let (model, plan) = lower(direct).unwrap();
        let (bound_model, mut bound_plan) = lower(&bound).unwrap();
        assert_eq!(bound_model, model);
        assert_eq!(bound_plan["source_sha256"], sha256_hex(&bound));
        let task = bound_plan["tasks"][0].as_object_mut().unwrap();
        assert_eq!(task.remove("await_binding"), Some(json!(name)));
        assert_eq!(bound_plan["tasks"], plan["tasks"]);
    }
}

#[test]
fn ready_result_bindings_can_coexist_with_a_custom_child() {
    let expr = "core::future::ready(x.wrapping_mul(3)).await";
    for fixture in [PASSIVE, WAKE] {
        let direct =
            format!("{fixture}\npub async fn eager(x: u32) -> u32 {{ {expr}.wrapping_sub(1) }}");
        let mixed = direct.replace(expr, &format!("let reply = {expr}; reply"));
        let (model, plan) = lower(&mixed).unwrap();
        assert_eq!(model, lower(&direct).unwrap().0);
        assert_eq!(plan["tasks"][1]["kind"], "ready");
        assert_eq!(plan["tasks"][1]["await_after"], 1);
        assert_eq!(plan["tasks"][1]["await_binding"], "reply");
        refused(&mixed.replace("reply.wrapping_sub", "x.wrapping_sub"));

        let (declaration, _) = fixture.split_once("pub async fn").unwrap();
        refused(&mixed.replace(fixture, declaration));
    }
}

#[test]
fn let_await_cannot_introduce_a_second_source_or_effect() {
    let ready = "pub async fn f(x: u32) -> u32 {
        let reply = std::future::ready(x).await;
        reply.wrapping_add(1)
    }";
    reject_edits(
        ready,
        &[
            ("let reply", "let mut reply"),
            ("let reply", "let ref reply"),
            ("let reply", "let reply @ _"),
            ("let reply", "let reply: u32"),
            ("let reply", "#[cfg(any())] let reply"),
            ("std::future::ready(x).await", "x"),
            ("std::future::ready(x)", "other(x)"),
            ("await;", "await else { return 0 };"),
            ("reply.wrapping_add(1)", "x.wrapping_add(1)"),
            ("reply.wrapping_add(1)", "core::future::ready(reply).await"),
            ("reply.wrapping_add(1)", "drop(reply); x"),
        ],
    );
    let controlled = CONTROLLED.replace("receiver.await", "let reply = receiver.await; reply");
    reject_edits(
        &controlled,
        &[
            ("receiver.await", "other.await"),
            ("receiver.await", "(&mut receiver).await"),
            ("receiver.await", "core::future::ready(3u32).await"),
            ("reply.wrapping_add(1)", "receiver.await"),
        ],
    );
}

#[test]
fn renamed_child_and_equivalent_spellings() {
    for fixture in [PASSIVE, WAKE] {
        let renamed = fixture
            .replace("PendingOnce", "Child")
            .replace("WakeOnce", "Child")
            .replace("polled", "seen")
            .replace("value", "word")
            .replace("cx", "context")
            .replace("let f =", "let task =")
            .replace("f.await", "task.await")
            .replace("Poll},", "Poll}")
            .replace("word: u32,\n}", "word: u32\n}")
            .replace("        word,", "        word: word");
        let (model, report) = lower(&renamed).unwrap();
        let (original, plan) = lower(fixture).unwrap();
        assert_eq!(model, original);
        assert_eq!(report["tasks"][0]["kind"], plan["tasks"][0]["kind"]);
        assert_eq!(report["tasks"][0]["input"], "word");
    }
    assert_eq!(
        lower(NEVER).unwrap().0,
        lower(&NEVER.replace("core::", "std::")).unwrap().0
    );
    let controlled = format!("{CONTROLLED}\npub async fn wait(r: Receiver) -> u32 {{ r.await }}");
    let (model, plan) = lower(&controlled).unwrap();
    assert_eq!(
        plan["tasks"][1],
        json!({"name":"wait","input":"r","kind":"controlled","ops":[]})
    );
    assert!(exports(&model).contains(&"wait_register".to_owned()));
}

#[test]
fn signatures_and_compilation_environment_are_closed() {
    reject_edits(
        NOAWAIT,
        &[
            ("pub async", "async"),
            ("pub async", "pub(crate) async"),
            ("pub async", "#![no_std]\npub async"),
            ("pub async", "#[cfg(any())] pub async"),
            ("async fn", "async unsafe fn"),
            ("async fn", "async extern \"C\" fn"),
            ("add(", "add<T>("),
            ("x: u32", "x: u32, y: u32"),
            ("x: u32", "#[allow(unused)] x: u32"),
            ("x: u32", "ref x: u32"),
            ("x: u32", "mut x: u32"),
            ("x: u32", "x: &u32"),
            ("x: u32", "(x,): (u32,)"),
            ("-> u32", "-> i32"),
            ("-> u32", "-> u32 where u32: Copy"),
            ("add(", "then("),
            ("add(", "r#await("),
            ("add(", "r#default("),
        ],
    );
}

#[test]
fn unknown_effects_and_ambiguous_names_are_not_erased() {
    for source in [
        "pub fn f(x:u32)->u32 { x }",
        "pub async fn f(x:u32)->u32 { x+1 }",
        "pub async fn f(x:u32)->u32 { custom::future::ready(x).await }",
        "mod std {} pub async fn f(x:u32)->u32 { std::future::ready(x).await }",
        "use core::future::ready; pub async fn f(x:u32)->u32 { ready(x).await }",
        "pub async fn f(x:u32)->u32 { work(); x }",
        "pub async fn f(x:u32)->u32 { x.wrapping_add(1i32) }",
        "pub async fn f(x:u32)->u32 { x.wrapping_mul(4294967296u32) }",
        "pub async fn f(x:u32)->u32 { x.wrapping_sub(x) }",
        "pub async fn f(x:u32)->u32 { other.await }",
        "pub async fn f(x:u32)->u32 { std::future::ready(core::future::ready(x).await).await }",
    ] {
        refused(source);
    }
}

#[test]
fn exported_helpers_cannot_replace_user_code_in_either_order() {
    for suffix in ["step", "wake", "register"] {
        let colliding = format!("pub fn add_{suffix}(x:u32)->u32 {{ x }}");
        for source in [
            format!("{NOAWAIT}{colliding}"),
            format!("{colliding}{NOAWAIT}"),
        ] {
            assert_eq!(lower(&source).unwrap_err(), "duplicate async export");
        }
        let host =
            format!("{CONTROLLED}\npub async fn controlled_{suffix}(r: Receiver)->u32{{r.await}}");
        assert_eq!(lower(&host).unwrap_err(), "duplicate async export");
    }
    refused(&format!("{NOAWAIT}{NOAWAIT}"));
}

#[test]
fn future_identity_fields_and_pin_are_exact() {
    reject_edits(
        PASSIVE,
        &[
            ("future::Future", "future::Future as Other"),
            ("pin::Pin", "pin::Pin as Projection"),
            ("PendingOnce", "Pin"),
            ("pub struct", "#[derive(Clone)] pub struct"),
            (
                "polled: bool,\n    value: u32",
                "value: u32,\n    polled: bool",
            ),
            ("polled: bool", "pub polled: bool"),
            ("value: u32,", "value: u32, extra: u32,"),
            ("type Output = u32", "type Output = bool"),
            ("Pin<&mut Self>", "&mut Self"),
            ("Pin<&mut Self>", "Pin<&Self>"),
            ("mut self:", "self:"),
            ("&mut Context", "&Context"),
            ("fn poll", "unsafe fn poll"),
        ],
    );
    refused(&format!(
        "{PASSIVE}\nimpl Drop for PendingOnce {{ fn drop(&mut self) {{}} }}"
    ));
}

#[test]
fn pending_child_cannot_change_effects_or_skip_the_move() {
    reject_edits(
        PASSIVE,
        &[
            ("if self.polled", "if !self.polled"),
            ("Ready(self.value)", "Ready(self.value.wrapping_add(1))"),
            ("self.polled = true;", "self.polled = false;"),
            ("let _ = cx;", "let _ = cx.waker().clone();"),
            ("Poll::Pending", "Poll::Ready(self.value)"),
            ("polled: false", "polled: true"),
            ("polled: false,\n        value,", "value, polled: false,"),
            ("        value,", "        value: value.wrapping_add(1),"),
            ("let f =", "let mut f ="),
            ("f.await", "value"),
            ("f.await", "other.await"),
            ("f.await", "(&mut f).await"),
            ("f.await", "drop(f); value"),
        ],
    );
    reject_edits(
        WAKE,
        &[
            (
                "cx.waker().wake_by_ref();",
                "cx.waker().wake_by_ref(); cx.waker().wake_by_ref();",
            ),
            (
                "self.polled = true;\n        cx.waker().wake_by_ref();",
                "cx.waker().wake_by_ref(); self.polled = true;",
            ),
            ("wake_by_ref()", "clone().wake()"),
        ],
    );
}

#[test]
fn controlled_and_never_require_their_exact_sources() {
    reject_edits(
        CONTROLLED,
        &[
            ("vetch_async_host", "other"),
            (
                "use vetch_async_host::Receiver;",
                "use other::Receiver as Receiver;",
            ),
            ("use vetch_async_host::Receiver;", "pub struct Receiver;"),
            ("async fn", "fn"),
            ("receiver: Receiver", "receiver: &mut Receiver"),
            ("receiver.await", "other.await"),
            ("receiver.await", "std::future::ready(7u32).await"),
            ("receiver.await", "receiver"),
        ],
    );
    reject_edits(
        NEVER,
        &[
            ("pending::<()>", "pending::<u32>"),
            ("pending::<()>()", "ready(())"),
            ("core::future", "custom::future"),
            (".await;", ".await; work();"),
        ],
    );
}
