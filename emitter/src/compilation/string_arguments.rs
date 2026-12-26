//! Unary text arguments use the same immutable content operations as the
//! private text paths. Admit only the exact move or loan consumed by a root.
use super::{BoundarySpec, Program, checked_manifest, close_at_boundary};
use crate::{
    llbc as l,
    scalar_core::{
        dispatch_prefix::nominals,
        owned_text::{Intrinsics, projected_mut::schedule::shared_str_copy, view::method::Method},
        promoted_str,
    },
};
use core_ir::{
    Block, Boundary, CompilationUnit, Function, Instruction, Operation, Terminator, Type, ValueId,
};
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) mod char_iter;
pub(super) mod char_predicates;
mod choice;
pub(crate) use choice::project as project_choice;
mod format;
pub(super) use format::candidate as format_root;
mod fresh_vector;
pub(super) use fresh_vector::producer as produce_text_vector;
mod moves;
mod optional;
pub(super) use moves::verify;
pub(super) mod results;
pub(super) mod returns;

type Result<T> = std::result::Result<T, String>;
const BAD: &str = "expected a closed unary text argument";
const MOVE: &str = "expected a String move before the generated conditional release";
const LOAN: &str = "expected a scoped shared str argument and its original call";

pub(super) fn text_vector_root(
    sig: &l::Signature,
    vectors: &crate::scalar_core::vectors::Intrinsics,
    text: &Intrinsics,
) -> bool {
    let is_text_vector = |ty: &l::Type| {
        vectors
            .element(ty)
            .ok()
            .flatten()
            .is_some_and(|e| text.is_string(e.get()))
    };
    (sig.inputs.is_empty() || matches!(sig.inputs.as_slice(),[arg] if is_text_vector(arg.get())))
        && is_text_vector(sig.output.get())
}

/// None selects the ordinary route. A failed text check never falls back.
pub fn compile_string_arguments(input: &[u8], spec: &[u8]) -> Result<Option<CompilationUnit>> {
    super::LlbcInput::new(input).string_arguments(spec)
}

pub(in crate::compilation) fn compile_input(
    decoded: &super::LlbcInput<'_>,
    spec: &[u8],
) -> Result<Option<CompilationUnit>> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = decoded.checked(&manifest)?;
    if let Some((program, boundary)) = super::byte_consumers(source, &manifest.roots)? {
        return close_at_boundary(program, profile, manifest, vec![], None, boundary).map(Some);
    }
    if let Some(program) = char_predicates::lower(source, &manifest.roots, profile)? {
        return close_at_boundary(
            program,
            profile,
            manifest,
            vec![],
            None,
            Boundary::CheckedRustStrings,
        )
        .map(Some);
    }
    if let Some(unit) = super::mixed::fields::selected(source, profile, &manifest)? {
        return Ok(Some(unit));
    }
    if let Some(program) =
        super::text_values::with_closures(source, decoded.bytes, &manifest.roots)?
    {
        return close_at_boundary(
            program,
            profile,
            manifest,
            vec![],
            None,
            Boundary::CheckedRustStrings,
        )
        .map(Some);
    }
    let mut text = Intrinsics::identify(source)?;
    let t = &source.translated;
    let vectors = crate::scalar_core::vectors::Intrinsics::type_metadata(source)?;
    let candidate = |d: &l::Declaration| {
        let Ok(sig) = serde_json::from_value::<l::Signature>(d.signature.clone()) else {
            return false;
        };
        sig.inputs
            .iter()
            .any(|v| promoted_str::shared_ref(v.get()) || text.is_string(v.get()))
            || format::candidate(source, d)
            || text_vector_root(&sig, &vectors, &text)
    };
    let selected = |d: &l::Declaration| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|n| manifest.roots.iter().any(|r| r == n))
    };
    if !t
        .fun_decls
        .iter()
        .flatten()
        .any(|d| selected(d) && candidate(d))
    {
        return Ok(None);
    }
    if t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern) {
        return Err(BAD.into());
    }
    if let Some((program, boundary)) = super::lower_text_calls(source, profile, &manifest.roots)? {
        return close_at_boundary(program, profile, manifest, vec![], None, boundary).map(Some);
    }
    let mut functions = Vec::new();
    // Reserve every public index before adding any private leaf. Only
    // the selected roots can be named in the manifest export table.
    let mut leaves = Leaves {
        base: manifest.roots.len(),
        bindings: Vec::new(),
    };
    for name in &manifest.roots {
        let d = selected_root(source, name)?;
        functions.push(lower(source, d, &mut text, Some(&mut leaves))?);
    }
    functions.extend(leaves.bindings.into_iter().map(|(_, body)| body));
    close_at_boundary(
        Program {
            functions,
            records: vec![],
            enums: vec![],
        },
        profile,
        manifest,
        vec![],
        None,
        Boundary::CheckedRustStrings,
    )
    .map(Some)
}

pub(super) fn selected_root<'a>(source: &'a l::Source, name: &str) -> Result<&'a l::Declaration> {
    let t = &source.translated;
    let mut matches = t.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && d.src == "Normal"
            && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
    });
    let d = matches.next().ok_or(BAD)?;
    if matches.next().is_some()
        || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
        || !nominals::closed_local(d)
        || !d.item_meta.attr_info.public
        || !matches!(d.item_meta.name.as_slice(),
                [l::PathPart::Ident {ident:(krate,a)}, l::PathPart::Ident {ident:(_,b)}]
                if krate == &t.crate_name && a == 0 && b == 0)
    {
        return Err(BAD.into());
    }
    Ok(d)
}

// The loans are bounded by this frame and never escape. Region
// numbers differ on a borrow and its reborrow even for the same value.
fn check_regions(value: &mut Value, limit: u64) -> Result<()> {
    match value {
        Value::Object(map) if map.contains_key("Body") => {
            if map.len() != 1 || !map["Body"].as_u64().is_some_and(|n| n < limit) {
                return Err(BAD.into());
            }
            map.insert("Body".into(), json!(0));
        }
        Value::Object(map) => {
            for v in map.values_mut() {
                check_regions(v, limit)?
            }
        }
        Value::Array(items) => {
            for v in items {
                check_regions(v, limit)?
            }
        }
        _ => {}
    }
    Ok(())
}

fn slot(id: usize, decl: &Value) -> Value {
    json!({"kind":{"Local":id},"ty":decl["ty"]})
}

pub(super) fn checked_string(source: &l::Source, text: &Intrinsics, ty: &Value) -> Result<()> {
    let parsed: l::Untagged<l::Type> = serde_json::from_value(ty.clone()).map_err(|_| BAD)?;
    let l::Type::Adt(a) = parsed.get() else {
        return Err(BAD.into());
    };
    let t = &source.translated.type_decls;
    let d = t.get(a.id).and_then(Option::as_ref).ok_or(BAD)?;
    if !text.is_string(parsed.get())
        || d.item_meta.lang_item.as_deref() != Some("String")
        || d.src != "Normal"
        || d.def_id != a.id
        || t.iter()
            .flatten()
            .filter(|e| e.def_id == a.id || e.item_meta.lang_item.as_deref() == Some("String"))
            .count()
            != 1
        || *ty != json!({"Untagged":{"Adt":{"id":a.id,"generics":args(json!([])),"builtin":null}}})
    {
        return Err(BAD.into());
    }
    Ok(())
}

fn args(regions: Value) -> Value {
    json!({"regions":regions,"types":[],"const_generics":[],"trait_refs":[]})
}

// Select the nominal wrapper independently of the ownership schedule.
// Both variants wrap an owned String, but use opposite tag order.
#[derive(Clone, Copy)]
enum TextOutput {
    Optional(l::Id),
    Result(l::Id),
}
impl TextOutput {
    fn adt(self, string: &Value, word: &Value) -> Value {
        let (id, types) = match self {
            Self::Optional(id) => (id, json!([string])),
            Self::Result(id) => (id, json!([string, word])),
        };
        let mut generics = args(json!([]));
        generics["types"] = types;
        json!({"id":id,"generics":generics,"builtin":null})
    }
    fn success(self) -> usize {
        usize::from(matches!(self, Self::Optional(_)))
    }
}

const PRIVATE: &str = "expected a closed private text predicate";

struct Leaves {
    base: usize,
    bindings: Vec<(l::Id, Function)>,
}

impl Leaves {
    fn check_target(
        source: &l::Source,
        caller: &l::Declaration,
        callee: &l::Declaration,
    ) -> Result<()> {
        let t = &source.translated;
        if !nominals::closed_local(callee)
            || callee.src != "Normal"
            || callee.item_meta.attr_info.public
            || caller.signature != callee.signature
            || callee.def_id == caller.def_id
            || !t
                .fun_decls
                .get(callee.def_id)
                .and_then(Option::as_ref)
                .is_some_and(|d| std::ptr::eq(d, callee))
            || !matches!(callee.item_meta.name.as_slice(),
                [l::PathPart::Ident {ident:(krate,a)}, l::PathPart::Ident {ident:(_,b)}]
                if krate == &t.crate_name && a==0 && b==0)
            || t.fun_decls
                .iter()
                .flatten()
                .filter(|d| {
                    d.item_meta.is_local
                        && d.item_meta.name.last().and_then(l::PathPart::ident)
                            == callee.item_meta.name.last().and_then(l::PathPart::ident)
                })
                .count()
                != 1
        {
            return Err("expected an exact private text target".into());
        }
        Ok(())
    }

    fn predicate(
        &mut self,
        source: &l::Source,
        caller: &l::Declaration,
        callee: &l::Declaration,
        text: &mut Intrinsics,
    ) -> Result<core_ir::FunctionId> {
        Self::check_target(source, caller, callee).map_err(|_| PRIVATE)?;
        let i = if let Some(i) = self
            .bindings
            .iter()
            .position(|(id, _)| *id == callee.def_id)
        {
            i
        } else {
            // The leaf has no permission to extend this call graph.
            let body = lower(source, callee, text, None)?;
            if body.parameters != [Type::Str] || body.result != Type::Bool {
                return Err(PRIVATE.into());
            }
            let i = self.bindings.len();
            self.bindings.push((callee.def_id, body));
            i
        };
        Ok(core_ir::FunctionId(self.base + i))
    }
}

fn checked_exit(b: &Value, steps: &[Value], cleanup: &Value) -> Result<()> {
    let unwind = cleanup["statements"].as_array().ok_or(BAD)?;
    let mut seen = BTreeSet::new();
    if !steps
        .iter()
        .chain(unwind)
        .all(|s| s["id"].as_u64().is_some_and(|id| seen.insert(id)))
        || steps[0]["kind"] != json!({"StorageLive":0})
        || steps[steps.len() - 2]["kind"] != json!({"StorageDead":1})
        || steps[steps.len() - 1]["kind"] != "Return"
        || unwind.len() != 2
        || unwind[0]["kind"] != json!({"StorageDead":1})
        || unwind[1]["kind"] != "UnwindResume"
        || b["body"]["id"].as_u64().is_none()
        || cleanup["id"].as_u64().is_none()
        || cleanup["id"] == b["body"]["id"]
    {
        return Err(BAD.into());
    }
    Ok(())
}

fn lower(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    leaves: Option<&mut Leaves>,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    let steps = b["body"]["statements"].as_array().ok_or(BAD)?;
    if leaves.is_some() && format::candidate(source, d) {
        return format::lower(source, d, text);
    }
    if leaves.is_some() && char_iter::candidate(source, d) {
        return char_iter::lower(source, d, text);
    }
    if leaves.is_some()
        && slots.len() == 2
        && steps.len() == 5
        && let Ok(sig) = serde_json::from_value::<l::Signature>(d.signature.clone())
        && text_vector_root(
            &sig,
            &crate::scalar_core::vectors::Intrinsics::type_metadata(source)?,
            text,
        )
    {
        return fresh_vector::transfer(source, d, text);
    }
    if leaves.is_some()
        && fresh_vector::layout(b, slots.len(), steps.len()).is_some()
        && let Ok(output) =
            serde_json::from_value::<l::Untagged<l::Type>>(d.signature["output"].clone())
        && crate::scalar_core::vectors::Intrinsics::type_metadata(source)?
            .element(output.get())?
            .is_some()
    {
        return fresh_vector::lower(source, d, text);
    }
    if b["locals"]["arg_count"] == 2
        && matches!((slots.len(), steps.len()), (5, 9) | (6, 16) | (6, 9))
        && slots[0]["ty"]["Untagged"]["Adt"]["id"]
            .as_u64()
            .is_some_and(|id| {
                source
                    .translated
                    .type_decls
                    .get(id as usize)
                    .and_then(Option::as_ref)
                    .is_some_and(l::option_schema::is_option_decl)
            })
    {
        let layout = TextOutput::Optional(l::option_schema::identify(source)?.ok_or(BAD)?);
        return if slots.len() == 5 {
            optional::lower(source, d, text, layout)
        } else {
            results::borrowed(source, d, text, layout)
        };
    }
    if b["locals"]["arg_count"] == 3 && (slots.len(), steps.len()) == (5, 10) {
        return choice::lower(source, d, text);
    }
    if matches!(
        (slots.len(), steps.len()),
        (2, 4) | (4, 10) | (5, 13) | (6, 16)
    ) {
        return returns::lower(source, d, text);
    }
    if d.body.as_object().is_none_or(|v| v.len() != 1)
        || b["locals"]["arg_count"] != 1
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && s["borrowck_constraints"] == json!([])
                && s["drop_flag_for"] == Value::Null
                && s["mutable"] == (i != 1)
        })
    {
        return Err(BAD.into());
    }
    let input = ValueId(0);
    // The only allowed cleanup retires the argument and resumes the
    // exception. Both the move and call paths check it before returning IR.
    let (ty, result, op, cleanup) = match (slots.as_slice(), steps.as_slice()) {
        ([ret, arg], [_, set, release, _, _]) => {
            let value = &arg["ty"];
            checked_string(source, text, value)?;
            let glue = text.standard_destructor(source)?;
            let unwind = &release["kind"]["Drop"]["on_unwind"];
            let expected_drop = json!({"Drop":{
                "place":slot(1,arg),"kind":"Conditional","on_unwind":unwind,
                "fn_ptr":{"kind":{"Fun":glue},"generics":args(json!([{"Body":0}]))}
            }});
            if b["bound_body_regions"] != 1
                || ret["ty"] != *value
                || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(false))
                || d.signature != nominals::signature(&[value], value)
                || set["kind"]
                    != json!({"Assign":[slot(0,ret),{"Use":[{"Move":slot(1,arg)},"Yes"]}]})
                || release["kind"] != expected_drop
            {
                return Err(MOVE.into());
            }
            (Type::String, Type::String, None, unwind)
        }
        ([ret, arg, tmp], [_, live, set, call, dead, _, _]) => {
            if live["kind"] != json!({"StorageLive":2}) || dead["kind"] != json!({"StorageDead":2})
            {
                return Err(LOAN.into());
            }
            let invoke = &call["kind"]["Call"];
            if call["kind"] != json!({"Call":invoke}) {
                return Err(LOAN.into());
            }
            let cleanup = &invoke["on_unwind"];
            let call: l::CallStatement =
                serde_json::from_value(invoke.clone()).map_err(|_| LOAN)?;
            let l::Function::Regular(target) = &call.call.func;
            let l::FunctionKind::Fun(callee) = target.kind;
            let resolved = nominals::function(source, callee)?;
            let raw = &arg["ty"]["Untagged"]["Ref"][1];
            let str_id = raw["Untagged"]["Adt"]["id"]
                .as_u64()
                .and_then(|i| usize::try_from(i).ok())
                .ok_or(LOAN)?;
            text.standalone_text(source, str_id)?;
            let view = json!({"Untagged":{"Adt":{"id":str_id,"generics":args(json!([])),"builtin":"Str"}}});
            let reference = |r: Value| json!({"Untagged":{"Ref":[r,view,"Shared"]}});
            let from = slot(1, arg);
            let value = &set["kind"]["Assign"][1];
            let output = &ret["ty"];
            if *raw != view
                || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(true))
                || d.signature
                    != nominals::signature(&[&reference(json!({"Var":{"Free":0}}))], output)
                || set["kind"] != json!({"Assign":[slot(2,tmp),value]})
            {
                return Err(LOAN.into());
            }
            let checked_call = |base: usize, extent: usize, region: usize| -> Result<()> {
                let target = json!({"Regular":{
                    "kind":{"Fun":callee}, "generics":args(json!([{"Body":region}]))
                }});
                let checked = json!({
                    "call":{"func":target,"args":[{"Move":slot(2,tmp)}],"safety":"Inherit"},
                    "dest":slot(0,ret),"on_unwind":cleanup
                });
                if b["bound_body_regions"] != extent
                    || arg["ty"] != reference(json!({"Body":base}))
                    || tmp["ty"] != reference(json!({"Body":base+1}))
                    || *invoke != checked
                {
                    return Err(LOAN.into());
                }
                Ok(())
            };
            // These are the two pinned Charon loan schedules. The unmodified
            // argument supplies both the pointer and length of a reborrow.
            let forwards = leaves.is_some()
                && resolved.item_meta.is_local
                && if let Ok(ty) = serde_json::from_value::<l::Untagged<l::Type>>(output.clone()) {
                    crate::scalar_core::vectors::Intrinsics::type_metadata(source)?
                        .element(ty.get())?
                        .is_some_and(|t| text.is_string(t.get()))
                } else {
                    false
                };
            let (base, extent, region, result, operation) = if forwards
                || output == &json!({"Untagged":{"Scalar":"Bool"}})
            {
                let size = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}});
                let borrowed = json!({"Ref":{
                    "place":{"kind":{"Projection":[from,"Deref"]},"ty":raw},
                    "kind":"Shared",
                    "ptr_metadata":{"Read":{"kind":{"Projection":[from,"PtrMetadata"]},"ty":size}}
                }});
                if value != &borrowed {
                    return Err(LOAN.into());
                }
                if forwards {
                    Leaves::check_target(source, d, resolved)?;
                    checked_call(1, 7, 6)?;
                    checked_exit(b, steps, cleanup)?;
                    // Direct shared reborrow and return only. This is a
                    // validated substitution. No private Core caller can
                    // inspect or reuse the freshly returned receiver.
                    // Only a public root can introduce a relay. check_target
                    // requires a private callee, so the next edge must end at
                    // a checked fresh producer, even on cyclic input.
                    let leaf = if d.item_meta.attr_info.public {
                        lower(source, resolved, text, leaves)?
                    } else {
                        fresh_vector::lower(source, resolved, text)?
                    };
                    if leaf.parameters != [Type::Str]
                        || leaf.result != Type::Vector(core_ir::VectorElement::String)
                    {
                        return Err(LOAN.into());
                    }
                    return Ok(leaf);
                }
                let op = if resolved.item_meta.is_local {
                    let function = leaves
                        .ok_or(PRIVATE)?
                        .predicate(source, d, resolved, text)?;
                    Operation::Call {
                        function,
                        arguments: vec![input],
                    }
                } else {
                    if text.validate_str_method(&call, true)? != Some(Method::IsEmpty) {
                        return Err(LOAN.into());
                    }
                    Operation::StrIsEmpty(input)
                };
                (1, 7, 6, Type::Bool, op)
            } else {
                checked_string(source, text, output)?;
                let copy = &value["Use"][0]["Copy"][1];
                if *value != json!({"Use":[{"Copy":[from,copy]},"Yes"]})
                    || !shared_str_copy(source, copy, raw, 12)
                    || copy["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0]
                        != json!({"Body":8})
                    || copy["Untagged"]["trait_decl_ref"]["generics"]["types"][0]
                        != reference(json!({"Body":7}))
                    || !text.validate_from_str_call(&call, true)?
                {
                    return Err(LOAN.into());
                }
                (4, 12, 1, Type::String, Operation::StringFromStr(input))
            };
            checked_call(base, extent, region)?;
            (Type::Str, result, Some(operation), cleanup)
        }
        _ => return Err(BAD.into()),
    };
    checked_exit(b, steps, cleanup)?;
    let exit = if op.is_some() { ValueId(1) } else { input };
    Ok(Function {
        parameters: vec![ty],
        result,
        blocks: vec![Block {
            parameters: vec![(input, ty)],
            instructions: op
                .into_iter()
                .map(|operation| Instruction {
                    result: exit,
                    operation,
                })
                .collect(),
            terminator: Terminator::Return(exit),
        }],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{FunctionId, Value as Runtime};

    #[test]
    #[ignore = "requires LLBC_TEXT_FORWARD extracted on the selected target"]
    fn checked_tail_return() {
        use core_ir::VectorElement;
        let source = std::fs::read(std::env::var_os("LLBC_TEXT_FORWARD").unwrap()).unwrap();
        let spec=br#"{"roots":["single","again","twice"],"exports":[{"name":"single","function":0},{"name":"again","function":1},{"name":"twice","function":2}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        assert_eq!(unit.functions().len(), 3);
        assert!(unit.host_capabilities().is_empty());
        for (id, count) in [1usize, 1, 2].into_iter().enumerate() {
            let root = FunctionId(id);
            let block = &unit.functions()[id].ir().blocks[0];
            assert!(
                !block
                    .instructions
                    .iter()
                    .any(|step| matches!(step.operation, Operation::Call { .. }))
            );
            for value in ["", "a\0b", "💚"] {
                assert_eq!(
                    unit.execute(root, &[Runtime::Str(value.into())], 32)
                        .unwrap(),
                    Runtime::vector(
                        VectorElement::String,
                        vec![Runtime::String(value.into()); count]
                    )
                );
                assert!(
                    unit.execute(root, &[Runtime::String(value.into())], 32)
                        .is_err()
                );
            }
        }
    }
    #[test]
    #[ignore = "requires the pinned standalone text extraction"]
    fn unary_text_calls_and_move() {
        let source = std::fs::read(std::env::var_os("LLBC_TEXT_ARGUMENTS").unwrap()).unwrap();
        let roots = ["empty", "own", "copy"];
        let exports = roots
            .iter()
            .enumerate()
            .map(|(index, name)| json!({"name":name,"function":index}))
            .collect::<Vec<_>>();
        let spec = serde_json::to_vec(
            &json!({"roots":roots,"exports":exports,"boundary":"checked_rust_scalars"}),
        )
        .unwrap();
        let unit = compile_string_arguments(&source, &spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        for value in ["", "a", "\0", "𝞅", "a\u{301}", "あ🇬🇧"] {
            let borrowed = || Runtime::Str(value.into());
            let owned = || Runtime::String(value.into());
            let invoke = |index, arg| unit.execute(FunctionId(index), &[arg], 16);
            assert_eq!(invoke(0, borrowed()), Ok(Runtime::Bool(value.is_empty())));
            assert_eq!(invoke(1, owned()), Ok(owned()));
            assert_eq!(invoke(2, borrowed()), Ok(owned()));
            assert!(invoke(0, owned()).is_err());
            assert!(invoke(1, borrowed()).is_err());
            assert!(invoke(2, owned()).is_err());
        }
        let first = backend_js::lower_unit(&unit).unwrap();
        assert_eq!(
            first.source(),
            backend_js::lower_unit(&unit).unwrap().source()
        );
    }

    #[test]
    #[ignore = "requires the private predicate extraction"]
    fn private_predicates() {
        let source = std::fs::read(std::env::var_os("LLBC_PRIVATE_PREDICATES").unwrap()).unwrap();
        let spec = |roots: &[&str], ids: &[usize]| {
            let exports = ids
                .iter()
                .enumerate()
                .map(|(i, id)| json!({"name":roots[i],"function":id}))
                .collect::<Vec<_>>();
            serde_json::to_vec(
                &json!({"roots":roots,"exports":exports,"boundary":"checked_rust_scalars"}),
            )
            .unwrap()
        };
        for names in [
            ["forwarded_blank", "forwarded_again", "forwarded"],
            ["forwarded", "forwarded_again", "forwarded_blank"],
        ] {
            let unit = compile_string_arguments(&source, &spec(&names, &[0, 1, 2]))
                .unwrap()
                .unwrap();
            assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
            assert_eq!(unit.functions().len(), 5);
            assert_eq!(unit.exports().len(), 3);
            for x in ["", " ", "\u{85}\u{3000}", "\u{feff}", "é\0🍂"] {
                for (i, name) in names.iter().enumerate() {
                    let execute = |arg| unit.execute(FunctionId(i), &[arg], 16);
                    let expected = if *name == "forwarded_blank" {
                        x.trim().is_empty()
                    } else {
                        x.is_empty()
                    };
                    assert_eq!(execute(Runtime::Str(x.into())), Ok(Runtime::Bool(expected)));
                    assert!(execute(Runtime::String(x.into())).is_err());
                }
            }
            assert_eq!(
                backend_js::lower_unit(&unit).unwrap().source(),
                backend_js::lower_unit(&unit).unwrap().source()
            );
        }
        for (name, id, message) in [
            ("forwarded", 1, "export must refer to a selected root"),
            ("empty_leaf", 0, BAD),
        ] {
            assert_eq!(
                compile_string_arguments(&source, &spec(&[name], &[id]))
                    .err()
                    .as_deref(),
                Some(message)
            );
        }
    }

    #[test]
    #[ignore = "requires the trim consumer extraction"]
    fn trim_consumers() {
        let source = std::fs::read(std::env::var_os("LLBC_TRIM_CONSUMERS").unwrap()).unwrap();
        let spec=br#"{"roots":["trimmed","trimmed_empty"],"exports":[{"name":"trimmed","function":0},{"name":"trimmed_empty","function":1}],"boundary":"checked_rust_scalars"}"#;
        let unit = compile_string_arguments(&source, spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        for x in [
            "",
            " ",
            "\u{85}\u{2000}\u{3000}",
            "\u{feff}",
            "\u{a0}🚲\0é\r\n",
            "a b",
            "\u{200b}",
        ] {
            for (i, want) in [
                Runtime::String(x.trim().into()),
                Runtime::Bool(x.trim().is_empty()),
            ]
            .into_iter()
            .enumerate()
            {
                let run = |arg| unit.execute(FunctionId(i), &[arg], 16);
                assert_eq!(run(Runtime::Str(x.into())), Ok(want));
                assert!(run(Runtime::String(x.into())).is_err());
            }
        }
        assert_eq!(
            backend_js::lower_unit(&unit).unwrap().source(),
            backend_js::lower_unit(&unit).unwrap().source()
        );
    }

    #[test]
    #[ignore = "requires the returned text extraction"]
    fn immutable_return_and_literal_order() {
        let source = std::fs::read(std::env::var_os("LLBC_RETURNED_VIEWS").unwrap()).unwrap();
        let roots = ["pass", "norm", "change", "insert", "dollar"];
        let exports = roots
            .iter()
            .enumerate()
            .map(|(i, n)| json!({"name":n,"function":i}))
            .collect::<Vec<_>>();
        let spec = serde_json::to_vec(&json!({
            "roots":roots, "exports":exports, "boundary":"checked_rust_scalars"
        }))
        .unwrap();
        let unit = compile_string_arguments(&source, &spec).unwrap().unwrap();
        assert_eq!(unit.boundary(), Boundary::CheckedRustStrings);
        for s in [
            "",
            "old",
            "oldold",
            "\u{85}a\u{feff}",
            " é🚴🏽\0old\t",
            "\u{3000}é\u{2000}",
        ] {
            let values = [
                s.to_owned(),
                s.trim().to_owned(),
                s.replace("old", "new"),
                s.replace("", "🍂"),
                s.replace("é", "$&\0"),
            ];
            for (i, expected) in values.into_iter().enumerate() {
                let apply = |v| unit.execute(FunctionId(i), &[v], 16);
                assert_eq!(
                    apply(Runtime::Str(s.into())),
                    Ok(Runtime::String(expected.into()))
                );
                assert!(apply(Runtime::String(s.into())).is_err());
            }
        }
        let first = backend_js::lower_unit(&unit).unwrap();
        assert_eq!(
            first.source(),
            backend_js::lower_unit(&unit).unwrap().source()
        );
    }
}
