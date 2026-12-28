//! Explicit Boolean assertions and the corresponding short-circuit panic sites.
//! The condition and message have already been evaluated into LLBC locals.
//! Only a checked non-returning panic call can become an explicit Core trap.
use super::{Env, Lower, RecordContext, Result, c, l, promoted_str};
use serde_json::{Value, json};

fn path(meta: &l::ItemMeta, expected: &[&str]) -> bool {
    meta.name.len() == expected.len()
        && meta.name.iter().zip(expected).all(|(part, expected)| {
            matches!(part, l::PathPart::Ident { ident: (name, id) } if name == expected && id == 0)
        })
}

fn message_type(ty: &l::Type) -> Option<&l::Adt> {
    let l::Type::Ref(_, pointee, l::Mutability::Shared) = ty else {
        return None;
    };
    let l::Type::Adt(adt) = pointee.get() else {
        return None;
    };
    promoted_str::shared_ref(ty).then_some(adt)
}

// Before Rust 2021 a literal message can call begin_panic<M: Any + Send>.
// The generic argument must be the same shared str as the message operand.
fn begin_panic(
    source: &l::Translated,
    target: &l::Declaration,
    instance: &l::Generics,
    message: &l::Adt,
) -> bool {
    let (Some([argument]), Some([any, send]), Some([first, second])) = (
        instance.get("types").map(Vec::as_slice),
        instance.get("trait_refs").map(Vec::as_slice),
        target.generics.get("trait_clauses").map(Vec::as_slice),
    ) else {
        return false;
    };
    let Ok(ty) = serde_json::from_value::<l::Untagged<l::Type>>(argument.clone()) else {
        return false;
    };
    let bound = |clause: &Value, actual: &Value, name: &[&str]| {
        let formal = &clause["trait_"]["skip_binder"];
        let reference = &actual["skip_binder"]["Untagged"]["trait_decl_ref"];
        let Some(id) = formal["id"].as_u64() else {
            return false;
        };
        source.trait_decls.iter().flatten().any(|declaration| {
            declaration.def_id as u64 == id
                && !declaration.item_meta.is_local
                && path(&declaration.item_meta, name)
        }) && formal["generics"]["types"] == json!([{"Untagged":{"TypeVar":{"Free":0}}}])
            && reference["id"] == id
            && reference["generics"]["types"] == json!([argument])
    };
    message_type(ty.get()) == Some(message)
        && instance
            .iter()
            .all(|(key, args)| matches!(key.as_str(), "types" | "trait_refs") || args.is_empty())
        && target.generics.get("types").is_some_and(|types| {
            types.as_slice() == [json!({"index":0,"name":"M","variance":"Contravariant"})]
        })
        && target
            .generics
            .iter()
            .all(|(key, args)| matches!(key.as_str(), "types" | "trait_clauses") || args.is_empty())
        && bound(first, any, &["core", "any", "Any"])
        && bound(second, send, &["core", "marker", "Send"])
}

fn standard_target(call: &l::Call, source: &l::Translated) -> bool {
    let l::Function::Regular(reference) = &call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    let Some(target) = source.fun_decls.iter().flatten().find(|d| d.def_id == id) else {
        return false;
    };
    let meta = &target.item_meta;
    if meta.is_local
        || meta.is_extern
        || !meta.attr_info.public
        || !meta.diagnostic_item.is_null()
        || meta.opacity != "Foreign"
        || target.body != "Opaque"
        || target.src != "Normal"
        || call.safety != "Inherit"
    {
        return false;
    }
    let plain = reference.generics.values().all(Vec::is_empty)
        && target.generics.values().all(Vec::is_empty);
    let inputs = match (meta.lang_item.as_deref(), call.args.as_slice()) {
        (Some("Panic" | "BeginPanic"), [l::Operand::Move(message)])
            if matches!(message.kind, l::PlaceKind::Local(_)) =>
        {
            let Some(adt) = message_type(message.ty.get()) else {
                return false;
            };
            if plain
                && meta.lang_item.as_deref() == Some("Panic")
                && path(meta, &["core", "panicking", "panic"])
            {
                json!([{"Untagged":{"Ref":["Static",{"Untagged":{"Adt":{
                    "id":adt.id,"builtin":"Str","generics":adt.generics}}},"Shared"]}}])
            } else if meta.lang_item.as_deref() == Some("BeginPanic")
                && path(meta, &["std", "panicking", "begin_panic"])
                && begin_panic(source, target, &reference.generics, adt)
            {
                json!([{"Untagged":{"TypeVar":{"Free":0}}}])
            } else {
                return false;
            }
        }
        (None, [])
            if plain
                && [
                    "unreachable_default_msg",
                    "todo_default_msg",
                    "panic_default_msg",
                    "unimplemented_default_msg",
                ]
                .iter()
                .any(|name| path(meta, &["core", "panicking", name])) =>
        {
            json!([])
        }
        _ => return false,
    };
    target.signature
        == json!({
            "is_unsafe":false, "abi":"Rust", "is_variadic":false, "inputs":inputs,
            "output":{"Untagged":"Never"}
        })
}

pub(super) fn check_target(call: &l::Call, records: &RecordContext<'_>) -> Result<()> {
    if !records
        .word_source
        .is_some_and(|source| standard_target(call, source))
    {
        return Err("unsupported assertion panic target".into());
    }
    Ok(())
}

pub(super) fn check(site: &l::AssertStatement, records: &RecordContext<'_>) -> Result<()> {
    if site.on_failure != "Panic" || !site.assert.check_kind.is_null() {
        return Err("only explicit panicking assertions are supported".into());
    }
    check_target(&site.assert.call, records)
}

impl Lower<'_> {
    fn failure_inputs(&self, call: &l::Call, unwind: Option<&l::Block>, env: &Env) -> Result<()> {
        let Some((last, prefix)) = unwind.and_then(|block| block.statements.split_last()) else {
            return Err("missing assertion unwind".into());
        };
        if !matches!(last.kind, l::StatementKind::UnwindResume)
            || !prefix.iter().all(|s| {
                matches!(s.kind, l::StatementKind::StorageDead(id)
                if self.locals.contains_key(&id))
            })
        {
            return Err("assertion unwind with cleanup is outside the subset".into());
        }
        if let [l::Operand::Move(message)] = call.args.as_slice() {
            let l::PlaceKind::Local(id) = message.kind else {
                return Err("assertion message must be a string local".into());
            };
            if !matches!(env.get(&id), Some((_, c::Type::Str)))
                || !matches!(message.ty.get(), l::Type::Ref(region, _, _)
                    if super::wire_views::body_region(region, self.body_regions))
            {
                return Err("assertion message must be a string local".into());
            }
        }
        Ok(())
    }

    pub(super) fn panic_inputs(&self, panic: &l::Panic, env: &Env) -> Result<()> {
        if self.records.literal_panic.panic(panic) {
            return Ok(());
        }
        self.failure_inputs(&panic.call, panic.on_unwind.as_ref(), env)
    }

    pub(super) fn assertion_condition(
        &self,
        site: &l::AssertStatement,
        env: &Env,
    ) -> Result<c::ValueId> {
        self.failure_inputs(&site.assert.call, Some(&site.on_unwind), env)?;
        let (l::Operand::Move(place) | l::Operand::Copy(place, _)) = &site.assert.cond else {
            return Err("assertion condition must be a local".into());
        };
        let l::PlaceKind::Local(id) = place.kind else {
            return Err("assertion condition must be a local".into());
        };
        if matches!(place.ty.get(), l::Type::Scalar(l::Scalar::Bool))
            && let Some(&(value, c::Type::Bool)) = env.get(&id)
        {
            return Ok(value);
        }
        Err("assertion condition must be bool".into())
    }

    pub(super) fn assertion_branch(
        &mut self,
        site: &l::AssertStatement,
        env: &Env,
        out: &mut Vec<c::Instruction>,
        success: c::Edge,
    ) -> Result<c::Terminator> {
        let condition = self.assertion_condition(site, env)?;
        if self.blocks.len() >= 128 {
            return Err("scalar Core block budget exceeded".into());
        }
        let failure = c::Edge {
            target: c::BlockId(self.blocks.len()),
            arguments: vec![],
        };
        self.blocks.push(Some(c::Block {
            parameters: vec![],
            instructions: vec![],
            terminator: c::Terminator::Trap(c::Trap::Explicit),
        }));
        // Match the source assertion predicate in either polarity. Evaluate
        // the operand once, then keep the success edge first in both cases.
        let condition = if site.assert.expected {
            condition
        } else {
            self.push(c::Operation::Not(condition), out)
        };
        Ok(c::Terminator::Branch {
            condition,
            yes: success,
            no: failure,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar_core::lower_raw;

    // Minimal structured Boolean body, with the same zero-argument failure
    // call as unreachable!(). Run both the straight-line and loop lowerers.
    fn body(expected: bool, in_loop: bool) -> Value {
        let boolean = json!({"Untagged":{"Scalar":"Bool"}});
        let local = |index: usize| json!({"kind":{"Local":index},"ty":boolean});
        let assertion = json!({"kind":{"Assert":{
            "assert":{"cond":{"Move":local(1)}, "expected":expected, "check_kind":null,
                "call":{"safety":"Inherit","args":[],
                    "func":{"Regular":{"kind":{"Fun":1},"generics":{}}}}},
            "on_failure":"Panic", "on_unwind":{"statements":[{"kind":"UnwindResume"}]}
        }}});
        let guard = if in_loop {
            json!({"kind":{"Loop":{"statements":[assertion,{"kind":{"Break":0}}]}}})
        } else {
            assertion
        };
        json!({"preset":"Aeneas", "type_decls":[], "global_decls":[], "fun_decls":[
            {"def_id":0, "generics":{}, "src":"Normal",
             "item_meta":{"name":[{"Ident":["input",0]},{"Ident":["guard",0]}],
                "is_local":true,"is_extern":false,"attr_info":{"public":true}},
             "signature":{"inputs":[boolean],"output":boolean,"is_variadic":false},
             "body":{"Structured":{"locals":{"arg_count":1,"locals":[
                {"index":0,"ty":boolean},{"index":1,"ty":boolean}]},
                "body":{"statements":[guard,{"kind":{"Assign":[local(0),
                    {"Use":[{"Const":{"Untagged":{"kind":{"Bool":true},"ty":boolean}}},"Yes"]}]}},
                    {"kind":"Return"}]}}}},
            {"def_id":1,"generics":{},"src":"Normal","body":"Opaque",
             "item_meta":{"name":[{"Ident":["core",0]},{"Ident":["panicking",0]},
                {"Ident":["unreachable_default_msg",0]}],"opacity":"Foreign","lang_item":null,
                "is_local":false,"is_extern":false,"attr_info":{"public":true}},
             "signature":{"is_unsafe":false,"abi":"Rust","is_variadic":false,
                "inputs":[],"output":{"Untagged":"Never"}}}
        ]})
    }

    fn compile(document: Value) -> Result<c::ValidatedFunction> {
        let source: l::Translated = serde_json::from_value(document).unwrap();
        let profile = c::PointerWidth::Bits64;
        let records = RecordContext {
            shared_profile: Some(profile),
            word_source: Some(&source),
            ..Default::default()
        };
        lower_raw(
            source.fun_decls[0].as_ref().unwrap(),
            &Default::default(),
            &records,
        )?
        .validate(profile)
        .map_err(|e| e.to_string())
    }

    #[test]
    fn success_and_failure_preserve_both_expected_polarities() {
        for expected in [true, false] {
            for in_loop in [true, false] {
                let f = compile(body(expected, in_loop)).unwrap();
                assert_eq!(
                    f.execute(&[c::Value::Bool(expected)]),
                    Ok(c::Value::Bool(true))
                );
                assert_eq!(
                    f.execute(&[c::Value::Bool(!expected)]),
                    Err(c::ExecutionError::Trap(c::Trap::Explicit))
                );
            }
        }
    }

    #[test]
    fn malformed_assertions_cannot_become_traps() {
        for (pointer, replacement, diagnostic) in [
            (
                "/1/item_meta/name/0/Ident/0",
                json!("other"),
                "unsupported assertion panic target",
            ),
            (
                "/1/signature/output",
                json!({"Untagged":{"Scalar":"Bool"}}),
                "unsupported assertion panic target",
            ),
            (
                "/1/item_meta/lang_item",
                json!("PanicFmt"),
                "unsupported assertion panic target",
            ),
            (
                "/0/body/Structured/body/statements/0/kind/Assert/on_failure",
                json!("UndefinedBehavior"),
                "only explicit panicking assertions are supported",
            ),
            (
                "/0/body/Structured/body/statements/0/kind/Assert/on_unwind/statements/0/kind",
                json!("Return"),
                "assertion unwind with cleanup is outside the subset",
            ),
            (
                "/0/body/Structured/body/statements/0/kind/Assert/assert/cond/Move/kind/Local",
                json!(0),
                "assertion condition must be bool",
            ),
        ] {
            let mut source = body(true, false);
            *source["fun_decls"].pointer_mut(pointer).unwrap() = replacement;
            assert_eq!(
                compile(source).err().as_deref(),
                Some(diagnostic),
                "{pointer}"
            );
        }
    }
}
