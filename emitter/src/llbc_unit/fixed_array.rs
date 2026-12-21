//! A private literal array indexed by one widened u32. Validate the entire
//! leaf before replacing either of the two immediately consumed shared loans.
use super::{Result, byte_slices, c, l};
use crate::scalar_core::{readonly_host_leaf, vectors};
use serde_json::{Value, json};
use std::collections::BTreeSet;

const SHAPE: &str = "fixed array lookup requires a closed safe u32 leaf";
const LITERAL: &str = "fixed array lookup requires 1 to 256 canonical u32 literals";
const SCHEDULE: &str =
    "fixed array lookup requires the original checked index and immediate shared read";

pub(super) enum Lookup {
    Inline(Vec<u32>),
    Bytes(Vec<u8>),
    Bound,
}

pub(super) fn candidate(body: &l::StructuredBody) -> bool {
    body.body.statements.iter().any(|s| {
        // Formatting can also build byte and argument arrays. They belong
        // to ordinary effect checking, not this u32 lookup recognizer.
        matches!(
            &s.kind,
            l::StatementKind::Assign(_, l::Rvalue::Aggregate(l::Aggregate::Array(ty, ..), _))
                if ty.get().unsigned("U32")
        )
    })
}

fn uint(width: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}

fn literal(width: &str, value: u32) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[width,value.to_string()]}},"ty":uint(width)}})
}

fn parse_literal(operand: &Value) -> Result<u32> {
    let value = operand
        .pointer("/Const/Untagged/kind/Integer/Unsigned/1")
        .and_then(Value::as_str)
        .and_then(|n| n.parse::<u32>().ok())
        .ok_or(LITERAL)?;
    if *operand != json!({"Const": literal("U32", value)}) {
        return Err(LITERAL.into());
    }
    Ok(value)
}

pub(super) fn check(
    source: &l::Source,
    decl: &l::Declaration,
    entries: &byte_slices::Intrinsics,
) -> Result<Lookup> {
    let body = &decl.body["Structured"];
    let word = uint("U32");
    let size = uint("Usize");
    if !decl.item_meta.is_local
        || decl.item_meta.is_extern
        || !decl.item_meta.attr_info.public
        || decl.item_meta.opacity != "Transparent"
        || decl.src != "Normal"
        || decl.item_meta.lang_item.is_some()
        || !decl.item_meta.diagnostic_item.is_null()
        || serde_json::to_value(&decl.generics).map_err(|_| SHAPE)?
            != json!({
                "regions":[], "types":[], "const_generics":[], "trait_clauses":[],
                "outlives":[], "trait_type_constraints":[]
            })
        || body["bound_body_regions"] != 0
    {
        return Err(SHAPE.into());
    }
    let inputs = decl.signature["inputs"].as_array().ok_or(SHAPE)?;
    if decl.signature
        != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":inputs,"output":word})
        || body["locals"]["arg_count"] != inputs.len()
    {
        return Err(SHAPE.into());
    }
    let locals = body["locals"]["locals"].as_array().ok_or(SHAPE)?;
    // An inline constructor with dynamic elements has no named binding.
    // Route it through the scalar evaluator so arithmetic still happens
    // before the index. The array plan authenticates every moved operand.
    let dynamic = body["body"]["statements"]
        .as_array()
        .ok_or(SCHEDULE)?
        .iter()
        .any(|row| {
            let value = &row["kind"]["Assign"][1]["Aggregate"];
            value[0]["Array"].is_array()
                && value[1]
                    .as_array()
                    .is_some_and(|ops| ops.iter().any(|op| op.get("Move").is_some()))
        });
    if dynamic
        || locals
            .iter()
            .any(|v| v["mutable"] == false && v["ty"]["Untagged"]["Array"].is_array())
    {
        if inputs.iter().enumerate().any(|(i, t)| {
            (*t != word && *t != json!({"Untagged":{"Scalar":"Bool"}}))
                || locals.get(i + 1).is_none_or(|v| v["mutable"] != false)
        }) {
            return Err(SHAPE.into());
        }
        // This selects the full scalar pass. It must still authenticate every
        // binding, reference and call before any operation can be emitted.
        return Ok(Lookup::Bound);
    }
    if inputs.as_slice() != [word.clone()] {
        return Err(SHAPE.into());
    }
    let steps = body["body"]["statements"].as_array().ok_or(SCHEDULE)?;
    if steps.len() != 20 {
        return Err(SCHEDULE.into());
    }
    let aggregate = &steps[2]["kind"]["Assign"][1]["Aggregate"];
    let operands = aggregate[1].as_array().ok_or(LITERAL)?;
    if !(1..=256).contains(&operands.len()) {
        return Err(LITERAL.into());
    }
    let values = operands
        .iter()
        .map(parse_literal)
        .collect::<Result<Vec<_>>>()?;
    let extent = literal("Usize", values.len() as u32);
    let array_kind = json!({"Array":[word,extent,null]});
    let array = json!({"Untagged":array_kind});
    let borrow = |ty| json!({"Untagged":{"Ref":["Erased",ty,"Shared"]}});
    let types = [
        word.clone(),
        word.clone(),
        array.clone(),
        size,
        word.clone(),
        borrow(array),
        borrow(word.clone()),
    ];
    if locals.len() != types.len()
        || locals.iter().enumerate().any(|(i, local)| {
            local["index"] != i
                || local["ty"] != types[i]
                || local["mutable"] != !matches!(i, 1 | 3)
                || local["borrowck_constraints"] != json!([])
                || local.get("drop_flag_for") != Some(&Value::Null)
        })
    {
        return Err(SHAPE.into());
    }

    let unit = &steps[10]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
    if !vectors::external_remove::canonical_unit(source, unit) {
        return Err(SCHEDULE.into());
    }
    let call = vectors::index::fixed_array::target(source, entries, &word, &extent)?;
    let unwind = &steps[12]["kind"]["Call"]["on_unwind"];
    let [abort] = unwind["statements"].as_array().ok_or(SCHEDULE)?.as_slice() else {
        return Err(SCHEDULE.into());
    };
    let mut ids = BTreeSet::new();
    for row in steps.iter().chain([abort]) {
        if !ids.insert(row["id"].as_u64().ok_or(SCHEDULE)?) {
            return Err(SCHEDULE.into());
        }
    }
    if abort["kind"] != "UndefinedBehavior" {
        return Err(SCHEDULE.into());
    }

    let copy_word = readonly_host_leaf::copy_u32(source)?;
    let copy_size = readonly_host_leaf::copy_usize(source)?;
    let local = |i: usize| json!({"kind":{"Local":i},"ty":types[i]});
    let read = json!({"kind":{"Projection":[local(6),"Deref"]},"ty":word});
    let live = |i: usize| json!({"StorageLive":i});
    let dead = |i: usize| json!({"StorageDead":i});
    let assign = |i: usize, value| json!({"Assign":[local(i),value]});
    // These are Charon's local roles for this expression form. Require the
    // same array, receiver, index, result and dereference throughout. The
    // declaration identities, literal contents and extent come from the input.
    let expected = [
        live(0),
        live(2),
        assign(2, json!({"Aggregate":[array_kind,operands]})),
        live(3),
        live(4),
        assign(4, json!({"Use":[{"Copy":[local(1),copy_word]},"Yes"]})),
        assign(
            3,
            json!({"UnaryOp":[{"Cast":types[3]["Untagged"]},{"Move":local(4)}]}),
        ),
        dead(4),
        json!({"Borrowck":{"FakeRead":local(2)}}),
        live(5),
        assign(
            5,
            json!({"Ref":{"place":local(2),"kind":"Shared","ptr_metadata":{
            "Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}}}),
        ),
        live(6),
        json!({"Call":{"call":{"func":call,"args":[{"Move":local(5)},
            {"Copy":[local(3),copy_size]}],"safety":"Inherit"},"dest":local(6),"on_unwind":unwind}}),
        assign(0, json!({"Use":[{"Copy":[read,copy_word]},"Yes"]})),
        dead(3),
        dead(2),
        dead(1),
        dead(6),
        dead(5),
        json!("Return"),
    ];
    if !steps.iter().map(|s| &s["kind"]).eq(expected.iter()) {
        return Err(SCHEDULE.into());
    }
    Ok(Lookup::Inline(values))
}

pub(super) fn lower<T: Into<u64>>(width: c::UInt, values: Vec<T>) -> c::Function {
    let word = c::Type::UInt(width);
    let input = c::ValueId(0);
    let mut instructions = vec![];
    let mut emit = |operation| {
        let result = c::ValueId(instructions.len() + 1);
        instructions.push(c::Instruction { result, operation });
        result
    };
    let values = values
        .into_iter()
        .map(|n| {
            emit(c::Operation::Literal(c::Value::UInt {
                ty: width,
                value: n.into(),
            }))
        })
        .collect();
    let array = emit(c::Operation::Array {
        element: width,
        values,
    });
    let index = emit(c::Operation::Cast {
        value: input,
        target: c::UInt::Usize,
    });
    let item = emit(c::Operation::ArrayGet { array, index });
    c::Function {
        parameters: vec![word],
        result: word,
        blocks: vec![c::Block {
            parameters: vec![(input, word)],
            instructions,
            terminator: c::Terminator::Return(item),
        }],
    }
}
