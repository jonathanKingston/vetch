//! A borrowed str or moved String, a copied condition and an owned success.
//! Validate the literal or argument error exit, transfer, and both unwind tails.
use super::*;
use crate::scalar_core::readonly_host_leaf::{copy_bool, copy_u32};
use core_ir::{
    BlockId, Edge, OptionPayload, ResultArm, ResultPayload, ResultType, UInt,
    result_packing::TextEntry,
};

const SHAPE: &str = "expected an exact conditional text Result";
const FROM: &str = "expected a checked String conversion loan";
const EXIT: &str = "expected exact text Result cleanup";

pub struct Results(pub(in crate::compilation) Vec<TextEntry>);

impl Results {
    pub(in crate::compilation) fn declarations(&self) -> String {
        self.0
            .iter()
            .map(|e| {
                let params = e.core().functions()[0]
                    .ir()
                    .parameters
                    .iter()
                    .map(|t| match t {
                        Type::Str | Type::String => "value: string",
                        Type::Bool => "condition: boolean",
                        Type::UInt(UInt::U32) => "code: number",
                        _ => unreachable!("TextEntry validates the parameter types"),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "export function {}({params}): {{ ok: string }} | {{ err: number }};\n",
                    e.core().exports()[0].name
                )
            })
            .collect()
    }
    pub fn emit(&self) -> Result<(String, String)> {
        let width = self.0.first().ok_or(SHAPE)?.core().profile();
        let names = self
            .0
            .iter()
            .map(|e| e.core().exports()[0].name.clone())
            .collect::<Vec<_>>();
        let module = backend_js::ClosedModule::new(width)
            .with_text_results(&self.0)
            .and_then(|m| m.finish(&names))
            .map_err(|e| e.to_string())?;
        Ok((module.source().into(), self.declarations()))
    }
}

pub fn compile_string_results(input: &[u8], spec: &[u8]) -> Result<Option<Results>> {
    super::super::LlbcInput::new(input).string_results(spec)
}

pub(in crate::compilation) fn compile_input(
    decoded: &super::super::LlbcInput<'_>,
    spec: &[u8],
) -> Result<Option<Results>> {
    let manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Scalars) {
        return Ok(None);
    }
    let (source, profile) = decoded.checked(&manifest)?;
    checked(source, profile, manifest, None)
}

pub fn compile_aeneas_text_results(input: &[u8], spec: &[u8]) -> Result<Results> {
    const INVALID: &str = "expected ordered text Result roots";
    let mut manifest = checked_manifest(spec)?;
    if !matches!(manifest.boundary, BoundarySpec::Text)
        || manifest.roots.len() != manifest.exports.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err(INVALID.into());
    }
    let (source, plans) = crate::aeneas_core::text_results::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    manifest.roots = super::super::payloads::result_roots(&manifest.roots)?;
    checked(
        &source,
        core_ir::PointerWidth::Bits64,
        manifest,
        Some(&plans),
    )?
    .ok_or_else(|| INVALID.into())
}

fn checked(
    source: &l::Source,
    profile: core_ir::PointerWidth,
    manifest: super::super::Manifest,
    plans: Option<&[Plan]>,
) -> Result<Option<Results>> {
    let Some(decl) = l::result_schema::identify(source)? else {
        return Ok(None);
    };
    let mut text = Intrinsics::identify(source)?;
    let t = &source.translated;
    let root = |f: &l::Declaration| {
        f.item_meta.is_local
            && f.src == "Normal"
            && f.item_meta
                .name
                .last()
                .and_then(l::PathPart::ident)
                .is_some_and(|n| manifest.roots.iter().any(|r| r == n))
    };
    if !t.fun_decls.iter().flatten().any(|d| {
        root(d)
            && serde_json::from_value::<l::Signature>(d.signature.clone())
                .ok()
                .is_some_and(|sig| {
                    sig.inputs
                        .iter()
                        .any(|v| promoted_str::shared_ref(v.get()) || text.is_string(v.get()))
                })
            && d.signature["output"]["Untagged"]["Adt"]["id"] == decl.def_id
    }) {
        return Ok(None);
    }
    if t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern) {
        return Err(SHAPE.into());
    }
    let mut functions = vec![];
    for (index, name) in manifest.roots.iter().enumerate() {
        let mut matches = t.fun_decls.iter().flatten().filter(|f| {
            root(f) && f.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
        });
        let d = matches.next().ok_or(SHAPE)?;
        if matches.next().is_some()
            || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
            || !nominals::closed_local(d)
            || !d.item_meta.attr_info.public
            || !matches!(d.item_meta.name.as_slice(),[l::PathPart::Ident{ident:(krate,k)},l::PathPart::Ident{ident:(_,n)}] if krate==&t.crate_name && k==0 && n==0)
        {
            return Err(SHAPE.into());
        }
        let layout = TextOutput::Result(decl.def_id);
        let ir = if d.body["Structured"]["locals"]["locals"]
            .as_array()
            .is_some_and(|s| s.len() == 5)
        {
            if plans.is_some() {
                return Err(SHAPE.into());
            }
            optional::lower(source, d, &mut text, layout)?
        } else {
            let plan = plans
                .map(|p| p.get(index).copied().ok_or(SHAPE))
                .transpose()?;
            checked_borrowed(source, d, &mut text, layout, plan)?
        };
        functions.push(ir);
    }
    let mut seen = BTreeSet::new();
    let mut entries = vec![];
    for e in manifest.exports {
        backend_js::validate_export_name(&e.name).map_err(|e| e.to_string())?;
        if !backend_js::is_binding_name(&e.name) || !seen.insert(e.name.clone()) {
            return Err(SHAPE.into());
        }
        entries.push(TextEntry::new(
            e.name,
            functions.get(e.function).ok_or(SHAPE)?.clone(),
            profile,
        )?);
    }
    if entries.is_empty() {
        return Err(SHAPE.into());
    }
    Ok(Some(Results(entries)))
}

pub(super) fn borrowed(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    layout: TextOutput,
) -> Result<Function> {
    checked_borrowed(source, d, text, layout, None)
}

fn checked_borrowed(
    source: &l::Source,
    d: &l::Declaration,
    text: &mut Intrinsics,
    layout: TextOutput,
    plan: Option<Plan>,
) -> Result<Function> {
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(SHAPE)?;
    let argc = match b["locals"]["arg_count"].as_u64() {
        Some(n @ (2 | 3)) => n as usize,
        _ => return Err(SHAPE.into()),
    };
    if (matches!(layout, TextOutput::Optional(_)) && argc != 2)
        || slots.len() != 2 * argc + 2
        || b["bound_body_regions"] != 13
        || d.body.as_object().is_none_or(|m| m.len() != 1)
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(true))
    {
        return Err(SHAPE.into());
    }
    let mut ids = optional::Ids::default();
    let steps = ids.kinds(&b["body"])?;
    let [_, _, _, select, yes @ ..] = steps.as_slice() else {
        return Err(SHAPE.into());
    };
    let branches = &select["Switch"]["branches"];
    let [fallthrough, no] = branches.as_array().ok_or(SHAPE)?.as_slice() else {
        return Err(SHAPE.into());
    };
    if !ids.kinds(fallthrough)?.is_empty() {
        return Err(SHAPE.into());
    }
    let no = ids.kinds(no)?;
    // Charon places the true edge after the switch. Bind the success
    // to its actual branch, then check the complete bodies of both arms.
    let positive = yes.len() == 10 + argc;
    let (ok, err) = if positive {
        (yes, no.as_slice())
    } else {
        (no.as_slice(), yes)
    };
    let condition = argc + 1;
    let owner = condition + 1 + usize::from(!positive && argc == 3);
    let temp = owner + 1;
    let code = if positive { temp + 1 } else { condition + 1 };
    let [_, _, copy, invoke, _, _, release, _, rest @ ..] = ok else {
        return Err(SHAPE.into());
    };

    let args_in = &slots[1..=argc];
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let view_index = args_in
        .iter()
        .position(|p| p["ty"]["Untagged"]["Ref"].is_array())
        .ok_or(SHAPE)?;
    let flag_index = args_in
        .iter()
        .position(|p| p["ty"] == boolean)
        .ok_or(SHAPE)?;
    let word_index = args_in.iter().position(|p| p["ty"] == word);
    if (argc == 3) != word_index.is_some() {
        return Err(SHAPE.into());
    }
    let str_id = args_in[view_index]["ty"]["Untagged"]["Ref"][1]["Untagged"]["Adt"]["id"]
        .as_u64()
        .ok_or(FROM)? as usize;
    text.standalone_text(source, str_id)?;
    let view = json!({"Untagged":{"Adt":{"id":str_id,"generics":args(json!([])),"builtin":"Str"}}});
    let reference = |region: Value| json!({"Untagged":{"Ref":[region,view,"Shared"]}});
    let body = |n: u32| reference(json!({"Body":n}));
    let string = &slots[owner]["ty"];
    checked_string(source, text, string)?;
    let adt = layout.adt(string, &word);
    let output = json!({"Untagged":{"Adt":adt}});
    let mut types = vec![&word; slots.len()];
    let arg = body(4);
    let loan = body(5);
    types[0] = &output;
    types[view_index + 1] = &arg;
    types[flag_index + 1] = &boolean;
    types[condition] = &boolean;
    types[owner] = string;
    types[temp] = &loan;
    let mut inputs = types[1..=argc].to_vec();
    let bound = reference(json!({"Var":{"Free":0}}));
    inputs[view_index] = &bound;
    if d.signature != nominals::signature(&inputs, &output)
        || !slots.iter().enumerate().all(|(i, s)| {
            s["index"] == i
                && &s["ty"] == types[i]
                && s["mutable"] == (i == 0 || i >= condition)
                && s["borrowck_constraints"] == json!([])
                && s.get("drop_flag_for") == Some(&Value::Null)
        })
    {
        return Err(SHAPE.into());
    }
    let local = |i: usize| slot(i, &slots[i]);
    let live = |i: usize| json!({"StorageLive":i});
    let dead = |i: usize| json!({"StorageDead":i});
    let aggregate = |variant: usize, operand: Value| json!({"Assign":[local(0),{"Aggregate":[{"Adt":[adt,variant,null]},[operand]]}]});
    let header = [
        live(0),
        live(condition),
        json!({"Assign":[local(condition),{"Use":[{"Copy":[local(flag_index+1),copy_bool(source)?]},"Yes"]}]}),
        json!({"Switch":{"data":{"scrutinee":{"Value":{"Move":local(condition)}},"branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean}},1]],"fallback":0},"branches":branches}}),
    ];
    let mut tail = (1..=condition).rev().map(dead).collect::<Vec<_>>();
    tail.push(json!("Return"));
    if steps[..4].iter().copied().ne(header.iter()) || rest.iter().copied().ne(tail.iter()) {
        return Err(SHAPE.into());
    }
    let error = if matches!(layout, TextOutput::Optional(_)) {
        let none = json!({"Assign":[local(0),{"Aggregate":[{"Adt":[adt,0,null]},[]]}]});
        if err.iter().copied().ne([none].iter().chain(&tail)) {
            return Err(SHAPE.into());
        }
        None
    } else if let Some(index) = word_index {
        let prefix = [
            live(code),
            json!({"Assign":[local(code),{"Use":[{"Copy":[local(index+1),copy_u32(source)?]},"Yes"]}]}),
            aggregate(1, json!({"Move":local(code)})),
            dead(code),
        ];
        if err.iter().copied().ne(prefix.iter().chain(&tail)) {
            return Err(SHAPE.into());
        }
        Some(ErrorInput::Parameter(index))
    } else {
        let (n, literal) = error_literal(err.first().ok_or(SHAPE)?, &word)?;
        if err
            .iter()
            .copied()
            .ne([aggregate(1, literal)].iter().chain(&tail))
        {
            return Err(SHAPE.into());
        }
        Some(ErrorInput::Literal(n))
    };
    let witness = &copy["Assign"][1]["Use"][0]["Copy"][1];
    if !shared_str_copy(source, witness, &view, 13)
        || witness["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0] != json!({"Body":8})
        || witness["Untagged"]["trait_decl_ref"]["generics"]["types"][0] != body(7)
    {
        return Err(FROM.into());
    }
    let call = &invoke["Call"];
    let callee = call["call"]["func"]["Regular"]["kind"]["Fun"]
        .as_u64()
        .ok_or(FROM)? as usize;
    nominals::function(source, callee)?;
    let checked: l::CallStatement = serde_json::from_value(call.clone()).map_err(|_| FROM)?;
    if !text.validate_from_str_call(&checked, true)? {
        return Err(FROM.into());
    }
    let glue = text.standard_destructor(source)?;
    let cleanup = &release["Drop"]["on_unwind"];
    let unwind = (1..=argc)
        .rev()
        .map(dead)
        .chain([json!("UnwindResume")])
        .collect::<Vec<_>>();
    for block in [&call["on_unwind"], cleanup] {
        if ids.kinds(block)?.into_iter().ne(unwind.iter()) {
            return Err(EXIT.into());
        }
    }
    let expected = [
        live(owner),
        live(temp),
        json!({"Assign":[local(temp),{"Use":[{"Copy":[local(view_index+1),witness]},"Yes"]}]}),
        json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":callee},"generics":args(json!([{"Body":1}]))}},
        "args":[{"Move":local(temp)}],"safety":"Inherit"},"dest":local(owner),"on_unwind":call["on_unwind"]}}),
        dead(temp),
        aggregate(layout.success(), json!({"Move":local(owner)})),
        json!({"Drop":{"place":local(owner),"kind":"Conditional","fn_ptr":{"kind":{"Fun":glue},"generics":args(json!([{"Body":12}]))},"on_unwind":cleanup}}),
        dead(owner),
    ];
    if ok[..8].iter().copied().ne(expected.iter()) {
        return Err(SHAPE.into());
    }
    let Some(error) = error else {
        if plan.is_some() {
            return Err(SHAPE.into());
        }
        return Ok(optional::producer(
            view_index,
            flag_index,
            positive,
            Type::Str,
        ));
    };
    // Functional roles determine the emitted function. The Charon witness
    // still authorizes the actual loan, conversion and both cleanup paths.
    let witness = Plan {
        view: view_index,
        flag: flag_index,
        positive,
        error,
    };
    let selected = plan.unwrap_or(witness);
    if selected != witness {
        return Err("Aeneas text Result disagrees with the original Rust branches".into());
    }
    Ok(producer(
        selected.view,
        selected.flag,
        selected.positive,
        selected.error,
        Type::Str,
    ))
}

pub(super) fn error_literal(step: &Value, word: &Value) -> Result<(u32, Value)> {
    let n =
        step["Assign"][1]["Aggregate"][1][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or(SHAPE)?;
    let literal = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32",n.to_string()]}},"ty":word}}});
    Ok((n, literal))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Plan {
    pub(crate) view: usize,
    pub(crate) flag: usize,
    pub(crate) positive: bool,
    pub(crate) error: ErrorInput,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ErrorInput {
    Literal(u32),
    Parameter(usize),
}

pub(super) fn producer(
    text: usize,
    flag: usize,
    positive: bool,
    error: ErrorInput,
    ty: Type,
) -> Function {
    let layout = ResultType::new(
        ResultPayload::Value(OptionPayload::String),
        ResultPayload::Value(OptionPayload::UInt(UInt::U32)),
    );
    let word = Type::UInt(UInt::U32);
    let v = ValueId;
    let mut params = vec![
        word;
        match error {
            ErrorInput::Literal(_) => 2,
            ErrorInput::Parameter(_) => 3,
        }
    ];
    params[text] = ty;
    params[flag] = Type::Bool;
    let n = params.len();
    let success = Edge {
        target: BlockId(1),
        arguments: vec![v(text)],
    };
    let mut failure = Edge {
        target: BlockId(2),
        arguments: vec![],
    };
    let mut fail = Block {
        parameters: vec![],
        instructions: vec![],
        terminator: Terminator::Return(v(n + 4)),
    };
    match error {
        ErrorInput::Parameter(i) => {
            failure.arguments.push(v(i));
            fail.parameters.push((v(n + 3), word));
        }
        ErrorInput::Literal(value) => fail.instructions.push(Instruction {
            result: v(n + 3),
            operation: Operation::Literal(core_ir::Value::UInt {
                ty: UInt::U32,
                value: value.into(),
            }),
        }),
    }
    fail.instructions.push(Instruction {
        result: v(n + 4),
        operation: Operation::Result {
            layout,
            arm: ResultArm::Err,
            payload: v(n + 3),
        },
    });
    let (yes, no) = if positive {
        (success, failure)
    } else {
        (failure, success)
    };
    let entry = Block {
        parameters: params
            .iter()
            .copied()
            .enumerate()
            .map(|(i, ty)| (v(i), ty))
            .collect(),
        instructions: vec![],
        terminator: Terminator::Branch {
            condition: v(flag),
            yes,
            no,
        },
    };
    let mut instructions = vec![];
    let payload = if ty == Type::Str {
        instructions.push(Instruction {
            result: v(n + 1),
            operation: Operation::StringFromStr(v(n)),
        });
        v(n + 1)
    } else {
        v(n)
    };
    instructions.push(Instruction {
        result: v(n + 2),
        operation: Operation::Result {
            layout,
            arm: ResultArm::Ok,
            payload,
        },
    });
    let ok = Block {
        parameters: vec![(v(n), ty)],
        instructions,
        terminator: Terminator::Return(v(n + 2)),
    };
    Function {
        parameters: params,
        result: Type::Result(layout),
        blocks: vec![entry, ok, fail],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core_ir::{self as c, FunctionId, Value as C};
    #[test]
    #[ignore = "requires LLBC_TEXT_PACKING extracted at the selected width"]
    fn ownership_and_tags() {
        let source = std::fs::read(std::env::var_os("LLBC_TEXT_PACKING").unwrap()).unwrap();
        let result=br#"{"roots":["owned","owned_reverse"],"exports":[{"name":"owned","function":0},{"name":"owned_reverse","function":1}],"boundary":"checked_rust_scalars"}"#;
        let option=br#"{"roots":["borrowed","borrowed_reverse"],"exports":[{"name":"borrowed","function":0},{"name":"borrowed_reverse","function":1}],"boundary":"checked_rust_scalars"}"#;
        let results = compile_string_results(&source, result).unwrap().unwrap();
        let options = compile_string_arguments(&source, option).unwrap().unwrap();
        assert_eq!(results.0.len(), 2);
        for (i, entry) in results.0.iter().enumerate() {
            let core = entry.core();
            let raw = core.functions()[0].ir();
            let Type::Result(layout) = raw.result else {
                panic!()
            };
            assert!(core.host_capabilities().is_empty() && options.host_capabilities().is_empty());
            let converts = |body: &Function| {
                body.blocks
                    .iter()
                    .flat_map(|b| &b.instructions)
                    .filter(|ins| matches!(ins.operation, Operation::StringFromStr(_)))
                    .count()
            };
            assert_eq!(converts(raw), 0);
            assert_eq!(converts(options.functions()[i].ir()), 1);
            for s in ["", "a\0b", "é", "🎯"] {
                for flag in [true, false] {
                    let ok = flag == (i == 0);
                    let args = |text: C| {
                        let mut a = [text, C::Bool(flag)];
                        if i == 1 {
                            a.reverse();
                        }
                        a
                    };
                    let owned = args(C::String(s.into()));
                    let borrowed = args(C::Str(s.into()));
                    let (arm, payload) = if ok {
                        (ResultArm::Ok, C::String(s.into()))
                    } else {
                        (
                            ResultArm::Err,
                            C::UInt {
                                ty: UInt::U32,
                                value: if i == 0 { 9 } else { u32::MAX.into() },
                            },
                        )
                    };
                    assert_eq!(
                        core.execute(FunctionId(0), &owned, 32).unwrap(),
                        C::Result {
                            layout,
                            arm,
                            payload: payload.into()
                        }
                    );
                    assert!(core.execute(core.exports()[0].function, &owned, 32).is_ok());
                    assert_eq!(
                        options.execute(FunctionId(i), &borrowed, 32).unwrap(),
                        C::Option {
                            payload: OptionPayload::String,
                            value: ok.then(|| C::String(s.into()).into())
                        }
                    );
                    assert!(core.execute(FunctionId(0), &borrowed, 32).is_err());
                    assert!(options.execute(FunctionId(i), &owned, 32).is_err());
                }
            }
        }
    }

    #[test]
    #[ignore = "requires the pinned conditional text Result fixture"]
    fn text_arms() {
        let source = std::fs::read(std::env::var_os("LLBC_STRING_RESULTS").unwrap()).unwrap();
        let spec=br#"{"roots":["copy_or_zero","copy_or_max"],"exports":[{"name":"copy_or_zero","function":0},{"name":"copy_or_max","function":1}],"boundary":"checked_rust_scalars"}"#;
        let entries = compile_string_results(&source, spec).unwrap().unwrap();
        assert_eq!(entries.0.len(), 2);
        for (entry, n) in entries.0.iter().zip([0, u32::MAX]) {
            let core = entry.core();
            assert_eq!(core.boundary(), Boundary::CheckedRustStrings);
            assert!(core.host_capabilities().is_empty());
            let Type::Result(layout) = core.functions()[0].ir().result else {
                panic!()
            };
            let raw = FunctionId(0);
            let functions = core.functions().iter().map(|f| f.ir().clone()).collect();
            let direct = c::CompilationUnit::validate_with_hosts(
                functions,
                vec![c::Export {
                    name: "raw".into(),
                    function: raw,
                }],
                core.boundary(),
                core.profile(),
                core.records().to_vec(),
                vec![],
                vec![],
            );
            assert!(matches!(
                direct,
                Err(c::UnitError::ResultExport(FunctionId(0)))
            ));
            let mut other = producer(0, 1, true, ErrorInput::Literal(n), Type::Str);
            other.parameters.reverse();
            assert!(TextEntry::new("other".into(), other, core.profile()).is_err());
            for s in ["", "a\0b", "é", "🎯"] {
                for ok in [true, false] {
                    let args = [C::Str(s.into()), C::Bool(ok)];
                    let (arm, payload) = if ok {
                        (ResultArm::Ok, C::String(s.into()))
                    } else {
                        (
                            ResultArm::Err,
                            C::UInt {
                                ty: UInt::U32,
                                value: n.into(),
                            },
                        )
                    };
                    assert_eq!(
                        core.execute(raw, &args, 32).unwrap(),
                        C::Result {
                            layout,
                            arm,
                            payload: payload.into()
                        }
                    );
                    let public = core.exports()[0].function;
                    assert!(core.execute(public, &args, 32).is_ok());
                    assert!(
                        core.execute(public, &[C::String(s.into()), C::Bool(ok)], 32)
                            .is_err()
                    );
                }
            }
        }
    }

    #[test]
    #[ignore = "requires LLBC_TEXT_RESULT_FLOW at host and wasm32"]
    fn argument_order() {
        let source = std::fs::read(std::env::var_os("LLBC_TEXT_RESULT_FLOW").unwrap()).unwrap();
        let names = [
            "word_last",
            "word_middle",
            "word_first",
            "flag_last",
            "flag_first",
            "text_last",
            "literal",
            "swapped",
        ];
        let spec = json!({"roots":names,"exports": names.iter().enumerate().map(|(i,name)|json!({"name":name,"function":i})).collect::<Vec<_>>(),"boundary":"checked_rust_scalars"});
        let entries = compile_string_results(&source, &serde_json::to_vec(&spec).unwrap())
            .unwrap()
            .unwrap();
        assert_eq!(entries.0.len(), names.len());
        let word = |n: u32| C::UInt {
            ty: UInt::U32,
            value: n.into(),
        };
        let s = Type::Str;
        let b = Type::Bool;
        let n = Type::UInt(UInt::U32);
        let orders = [
            &[s, b, n][..],
            &[s, n, b],
            &[n, b, s],
            &[n, s, b],
            &[b, s, n],
            &[b, n, s],
            &[s, b],
            &[b, s],
        ];
        for (i, e) in entries.0.iter().enumerate() {
            let core = e.core();
            let ir = core.functions()[0].ir();
            let Type::Result(layout) = ir.result else {
                panic!()
            };
            assert_eq!(ir.parameters, orders[i]);
            for flag in [true, false] {
                for code in [0, 17, u32::MAX] {
                    let args = orders[i]
                        .iter()
                        .map(|t| match t {
                            Type::Str => C::Str("é".into()),
                            Type::Bool => C::Bool(flag),
                            _ => word(code),
                        })
                        .collect::<Vec<_>>();
                    let positive = matches!(i, 0 | 2 | 4 | 7);
                    let (arm, payload) = if flag == positive {
                        (ResultArm::Ok, C::String("é".into()))
                    } else {
                        (
                            ResultArm::Err,
                            word(match i {
                                6 => 4,
                                7 => 9,
                                _ => code,
                            }),
                        )
                    };
                    assert_eq!(
                        core.execute(FunctionId(0), &args, 32).unwrap(),
                        C::Result {
                            layout,
                            arm,
                            payload: payload.into()
                        }
                    );
                    assert!(core.execute(core.exports()[0].function, &args, 32).is_ok());
                }
            }
        }
    }
}
