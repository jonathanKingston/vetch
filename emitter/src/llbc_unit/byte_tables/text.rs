//! Closed, immutable UTF-8 windows selected by a byte. All 256 windows must
//! be in bounds and valid before the standard conversion can be eliminated.
//! The ABI observes only immutable contents. Address and lifetime identity
//! never escape, so the exported string is an owned Core snapshot.
use super::*;
use crate::{
    compilation::Program,
    scalar_core::{longs, owned_text, ranges::evidence},
};
use std::sync::Arc;

const ROOT: &str = "static text lookup requires one closed safe byte to static str root";
const DATA: &str = "static text lookup requires a private immutable byte literal";
const WINDOWS: &str = "static text lookup requires bounded valid UTF-8 windows for every byte";
const READ: &str = "static text lookup requires a checked byte range and a direct shared read";
const CONVERT: &str = "static text lookup requires the standard borrowed UTF-8 conversion";
const MAX_BYTES: usize = 16 * 1024;

fn number(value: &Value) -> Result<usize> {
    let n = value["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse::<usize>().ok())
        .ok_or(WINDOWS)?;
    require(
        (1..=MAX_BYTES).contains(&n) && *value == literal("Usize", n),
        WINDOWS,
    )?;
    Ok(n)
}

fn windows(data: &[u8], stride: usize, width: usize) -> Result<Vec<Arc<str>>> {
    // Restrict the full table and expanded vector, including overlapping windows.
    require(
        data.len() <= MAX_BYTES && width <= MAX_BYTES / LIMIT,
        WINDOWS,
    )?;
    let text = std::str::from_utf8(data).map_err(|_| WINDOWS)?;
    (0..LIMIT)
        .map(|byte| {
            let start = byte.checked_mul(stride).ok_or(WINDOWS)?;
            let end = start.checked_add(width).ok_or(WINDOWS)?;
            // Any accepted endpoint fits in both Rust pointer profiles.
            text.get(start..end)
                .map(Arc::from)
                .ok_or_else(|| WINDOWS.into())
        })
        .collect()
}

fn program(values: Vec<Arc<str>>) -> Program {
    use c::{Instruction, Operation, UInt, ValueId as Id};
    let ty = c::Type::UInt(UInt::U8);
    let body = c::Block {
        parameters: vec![(Id(0), ty)],
        instructions: vec![
            Instruction {
                result: Id(1),
                operation: Operation::TextVectorLiteral(values),
            },
            Instruction {
                result: Id(2),
                operation: Operation::Cast {
                    value: Id(0),
                    target: UInt::Usize,
                },
            },
            Instruction {
                result: Id(3),
                operation: Operation::VectorIndex {
                    vector: Id(1),
                    index: Id(2),
                },
            },
        ],
        terminator: c::Terminator::Return(Id(3)),
    };
    Program {
        functions: vec![c::Function {
            parameters: vec![ty],
            result: c::Type::String,
            blocks: vec![body],
        }],
        enums: vec![],
        records: vec![],
    }
}

/// Resolve just the exact standard conversion and its lifetime relationship.
/// Its precondition is separately established on every possible input.
fn conversion(t: &l::Translated, n: usize, slice: &Value, text: &Value) -> Result<Value> {
    let f = t.fun_decls.get(n).and_then(Option::as_ref).ok_or(CONVERT)?;
    let path = evidence::foreign(
        &f.item_meta,
        "core::str::converts::from_utf8_unchecked",
        None,
        Some("str_from_utf8_unchecked"),
    )
    .ok_or(CONVERT)?;
    evidence::indexed(t, json!({"Fun":n}), &path).ok_or(CONVERT)?;
    require(
        t.fun_decls
            .iter()
            .flatten()
            .filter(|candidate| {
                candidate.item_meta.diagnostic_item == "str_from_utf8_unchecked"
                    || const_items::same_name(&path, &candidate.item_meta.name)
            })
            .count()
            == 1,
        CONVERT,
    )?;
    let mut p = params();
    p["regions"] = json!([{"index":0,"name":null,"variance":"Invariant","mutability":"Unknown","late_bound":true}]);
    let shared = |ty: &Value| reference(json!({"Var":{"Free":0}}), ty, "Shared");
    require(
        f.def_id == n
            && f.item_meta.has_errors == Some(false)
            && f.body == "Opaque"
            && f.src == "Normal"
            && json!(f.generics) == p
            && f.signature
                == json!({"is_unsafe":true,"abi":"Rust","is_variadic":false,
        "inputs":[shared(slice)],"output":shared(text)}),
        CONVERT,
    )?;
    let mut generics = args();
    generics["regions"] = json!([{"Body":24}]);
    Ok(json!({"Regular":{"kind":{"Fun":n},"generics":generics}}))
}

fn checked_call(
    seen: &mut Seen,
    row: &Value,
    target: Value,
    args: Value,
    dest: Value,
) -> Result<()> {
    let unwind = &row["Call"]["on_unwind"];
    let cleanup = seen.rows(unwind, 4)?;
    require(
        cleanup
            .into_iter()
            .eq([dead(16), dead(5), dead(1), json!("UnwindResume")].iter())
            && row
                == &json!({"Call":{"call":{"func":target,"args":args,"safety":"Inherit"},
                "dest":dest,"on_unwind":unwind}}),
        READ,
    )
}

impl Table<'_> {
    fn text_windows(
        &self,
        seen: &mut Seen,
        body: &Value,
        rows: &[&Value],
        text: &Value,
        global: usize,
    ) -> Result<(usize, usize)> {
        let t = &self.source.translated;
        let slice = json!({"Untagged":{"Slice":[byte(),null]}});
        let range = &rows[30]["Assign"][0]["ty"];
        let types = [
            local_ref(1, text),
            byte(),
            size(),
            size(),
            byte(),
            size(),
            local_ref(2, text),
            local_ref(4, &slice),
            local_ref(5, &slice),
            local_ref(6, &slice),
            local_ref(8, &self.array),
            local_ref(11, &local_ref(12, &self.array)),
            range.clone(),
            size(),
            size(),
            size(),
            size(),
        ];
        locals(body, 25, 1, &types, &[1, 2, 6, 8, 9, 11])?;
        let l = |i: usize| raw_local(i, &types[i]);
        let mv = |i| json!({"Move":l(i)});
        let set = |i, v: Value| json!({"Assign":[l(i),v]});
        let cp = |i| json!({"Copy":[l(i),self.copy_size]});
        let view = |i, ty: &Value| {
            json!({"Ref":{
                "place":deref(l(i),ty),"kind":"Shared",
                "ptr_metadata":{"Read":{"kind":{"Projection":[l(i),"PtrMetadata"]},"ty":size()}}
            }})
        };
        let callee = |i: usize| id(&rows[i]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]);
        let widen = callee(7)?;
        longs::widen::byte_to_size(t, widen).ok_or(READ)?;
        let from = t
            .fun_decls
            .get(widen)
            .and_then(Option::as_ref)
            .ok_or(READ)?;
        witnesses::indexed(t, json!({"Fun":widen}), &from.item_meta)?;
        let (_, from_trait) = witnesses::owner(t, id(&from.src["TraitImpl"]["impl_ref"]["id"])?)?;
        let methods = from_trait.details.get("methods").ok_or(READ)?;
        require(
            methods[0]["skip_binder"]["item_meta"]["has_errors"] == false,
            READ,
        )?;
        checked_call(
            seen,
            rows[7],
            json!({"Regular":{"kind":{"Fun":widen},"generics":args()}}),
            json!([mv(4)]),
            l(3),
        )?;
        let index = fixed_array::range_target(
            self.source,
            &byte(),
            &self.extent,
            range,
            json!({"Body":20}),
        )?;
        witnesses::index(self, &index, false)?;
        checked_call(seen, rows[33], index, json!([mv(10), mv(12)]), l(9))?;
        let decoder = conversion(t, callee(38)?, &slice, text)?;
        checked_call(seen, rows[38], decoder, json!([mv(7)]), l(6))?;

        let stride = number(&rows[9]["Assign"][1]["BinaryOp"][2]["Const"])?;
        let width = number(&rows[27]["Assign"][1]["BinaryOp"][2]["Const"])?;
        let data = json!({"kind":{"Global":{"id":global,"generics":args()}},"ty":local_ref(15,&self.array)});
        let base = deref(deref(l(11), &local_ref(16, &self.array)), &self.array);
        let expected = [
            live(0),
            live(5),
            live(16),
            live(2),
            live(3),
            live(4),
            set(4, use_(json!({"Copy":[l(1),self.copy_byte]}))),
            rows[7].clone(),
            dead(4),
            set(
                5,
                json!({"BinaryOp":[{"Mul":"Panic"},cp(3),{"Const":literal("Usize",stride)}]}),
            ),
            set(2, use_(mv(5))),
            dead(3),
            json!({"Borrowck":{"FakeRead":l(2)}}),
            live(6),
            live(7),
            live(8),
            live(9),
            live(10),
            live(11),
            set(11, borrow(data, "Shared", self.unit)),
            set(10, borrow(base, "Shared", self.unit)),
            live(12),
            live(13),
            set(13, use_(cp(2))),
            live(14),
            live(15),
            set(15, use_(cp(2))),
            set(
                16,
                json!({"BinaryOp":[{"Add":"Panic"},cp(15),{"Const":literal("Usize",width)}]}),
            ),
            set(14, use_(mv(16))),
            dead(15),
            set(
                12,
                json!({"Aggregate":[{"Adt":[range["Untagged"]["Adt"],null,null]},[mv(13),mv(14)]]}),
            ),
            dead(14),
            dead(13),
            rows[33].clone(),
            dead(12),
            dead(10),
            set(8, view(9, &slice)),
            set(7, view(8, &slice)),
            rows[38].clone(),
            set(0, view(6, text)),
            dead(7),
            dead(2),
            dead(11),
            dead(9),
            dead(8),
            dead(6),
            dead(16),
            dead(5),
            dead(1),
            json!("Return"),
        ];
        require(rows.iter().copied().eq(expected.iter()), READ)?;
        Ok((stride, width))
    }
}

pub(crate) fn lower(source: &l::Source, roots: &[String]) -> Result<Option<Program>> {
    let [name] = roots else { return Ok(None) };
    let t = &source.translated;
    let mut found = t.fun_decls.iter().flatten().filter(|f| {
        f.item_meta.is_local
            && f.src == "Normal"
            && f.item_meta.name.last().and_then(l::PathPart::ident) == Some(name.as_str())
    });
    let Some(f) = found.next() else {
        return Ok(None);
    };
    let output = &f.signature["output"]["Untagged"]["Ref"];
    if f.signature["inputs"] != json!([byte()]) || output[1]["Untagged"]["Adt"]["builtin"] != "Str"
    {
        return Ok(None);
    }
    require(
        found.next().is_none()
            && f.item_meta.attr_info.public
            && t.fun_decls.iter().enumerate().all(|(n, d)| {
                d.as_ref()
                    .is_none_or(|d| d.def_id == n && !d.item_meta.is_extern)
            })
            && t.type_decls
                .iter()
                .enumerate()
                .all(|(n, d)| d.as_ref().is_none_or(|d| d.def_id == n))
            && t.global_decls
                .iter()
                .enumerate()
                .all(|(n, d)| d.as_ref().is_none_or(|d| d.def_id == n)),
        ROOT,
    )?;
    let str_id = id(&output[1]["Untagged"]["Adt"]["id"])?;
    owned_text::Intrinsics::default().standalone_text(source, str_id)?;
    let str_decl = t
        .type_decls
        .get(str_id)
        .and_then(Option::as_ref)
        .ok_or(ROOT)?;
    evidence::indexed(t, json!({"Type":str_id}), &json!([{"Builtin":["Str",0]}])).ok_or(ROOT)?;
    require(
        str_decl.item_meta.has_errors == Some(false) && str_decl.ptr_metadata == "Length",
        ROOT,
    )?;
    let text = json!({"Untagged":{"Adt":{"id":str_id,"builtin":"Str","generics":args()}}});
    checked_function(source, f, &reference(json!("Static"), &text, "Shared"))?;
    let body = &f.body["Structured"];
    let mut seen = Seen::default();
    let rows = seen.rows(&body["body"], 50)?;
    let g = id(&rows[19]["Assign"][1]["Ref"]["place"]["kind"]["Global"]["id"])?;
    let global = t.global_decls.get(g).and_then(Option::as_ref).ok_or(DATA)?;
    let length = number(&global.ty["Untagged"]["Ref"][1]["Untagged"]["Array"][1])?;
    let extent = literal("Usize", length);
    let array = json!({"Untagged":{"Array":[byte(),extent,null]}});
    let unit = &global.ptr_metadata["Untagged"]["ty"];
    let layout = |kind: &str| {
        json!({
            "chosen":{"Untagged":{"Constant":{"Untagged":{"ty":size(),"kind":{(kind):global.ty}}}}},
            "guarantee":null
        })
    };
    require(
        global.global_kind
            == json!({"Static":{"is_mut":false,"is_safe":true,"is_thread_local":false}})
            && global.item_meta["attr_info"]
                == json!({"attributes":[],"inline":null,"rename":null,"public":false,"exported":false})
            && global.ty == reference(json!("Static"), &array, "Shared")
            && global.size == layout("SizeOf")
            && global.align == layout("AlignOf")
            && external_remove::canonical_unit(source, unit),
        DATA,
    )?;
    let init = const_items::initializer(t, global).map_err(|_| DATA)?;
    require(
        init.item_meta.is_local
            && init.item_meta.has_errors == Some(false)
            && init.item_meta.opacity == "Transparent",
        DATA,
    )?;
    let table = Table {
        source,
        array,
        extent,
        length,
        unit,
        copy_byte: copies::copy_u8(source)?,
        copy_size: copies::copy_usize(source)?,
    };
    witnesses::copies(&table)?;
    let bytes = table.literals(&init.body["Structured"], true)?;
    let (stride, width) = table.text_windows(&mut seen, body, &rows, &text, g)?;
    Ok(Some(program(windows(&bytes, stride, width)?)))
}
