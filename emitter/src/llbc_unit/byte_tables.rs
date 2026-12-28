//! Byte-indexed constant tables. Recover only a private checked access to a
//! closed byte array. No borrow, table constructor or write escapes into JS.
mod helper;
pub(super) mod text;
mod witnesses;
use super::{RecordContext, Result, c, l};
use crate::scalar_core::{
    const_items, readonly_host_leaf as copies,
    vectors::{external_remove, index::fixed_array},
};
use serde_json::{Value, json};
use std::collections::BTreeSet;

const SHAPE: &str = "constant byte lookup requires a closed checked u8 index";
const INIT: &str = "constant byte lookup requires an immutable local array initializer";
const LOOP: &str = "constant byte table requires a bounded complete private fill";
const HELPER: &str = "constant byte table requires a closed safe byte computation";
const EVIDENCE: &str = "constant byte table requires standard Copy, Clone and repeat";
const LIMIT: usize = 256;

fn require(ok: bool, msg: &str) -> Result<()> {
    if ok { Ok(()) } else { Err(msg.into()) }
}
fn id(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|v| v.try_into().ok())
        .ok_or_else(|| SHAPE.into())
}
fn args() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]})
}
fn params() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]})
}
fn uint(width: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":width}}}})
}
fn byte() -> Value {
    uint("U8")
}
fn size() -> Value {
    uint("Usize")
}
fn boolean() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn literal(width: &str, n: usize) -> Value {
    json!({"Untagged":{"kind":{"Integer":{"Unsigned":[width,n.to_string()]}},"ty":uint(width)}})
}
fn parse_byte(v: &Value) -> Result<u8> {
    let n = v["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|s| s.parse::<u8>().ok())
        .ok_or(INIT)?;
    require(*v == json!({"Const":literal("U8",n.into())}), INIT)?;
    Ok(n)
}
fn reference(region: Value, ty: &Value, kind: &str) -> Value {
    json!({"Untagged":{"Ref":[region,ty,kind]}})
}
fn local_ref(index: usize, ty: &Value) -> Value {
    reference(json!({"Body":index}), ty, "Shared")
}
fn live(i: usize) -> Value {
    json!({"StorageLive":i})
}
fn dead(i: usize) -> Value {
    json!({"StorageDead":i})
}
fn use_(op: Value) -> Value {
    json!({"Use":[op,"Yes"]})
}
fn deref(local: Value, ty: &Value) -> Value {
    json!({"kind":{"Projection":[local,"Deref"]},"ty":ty})
}
fn borrow(place: Value, kind: &str, unit: &Value) -> Value {
    json!({"Ref":{"place":place,"kind":kind,"ptr_metadata":{"Const":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}}}}})
}
fn raw_local(i: usize, ty: &Value) -> Value {
    json!({"kind":{"Local":i},"ty":ty})
}
fn scalar_function(source: &l::Source, decl: &l::Declaration) -> Result<()> {
    checked_function(source, decl, &byte())
}

fn checked_function(source: &l::Source, decl: &l::Declaration, output: &Value) -> Result<()> {
    witnesses::indexed(
        &source.translated,
        json!({"Fun":decl.def_id}),
        &decl.item_meta,
    )?;
    require(
        decl.src == "Normal"
            && decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.item_meta.opacity == "Transparent"
            && decl.item_meta.lang_item.is_none()
            && decl.item_meta.diagnostic_item.is_null()
            && json!(decl.generics) == params()
            && decl.signature
                == json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[byte()],"output":output}),
        SHAPE,
    )
}

/// The pinned format numbers blocks and statements in distinct namespaces.
#[derive(Default)]
struct Seen {
    blocks: BTreeSet<usize>,
    statements: BTreeSet<usize>,
}
impl Seen {
    fn rows<'a>(&mut self, block: &'a Value, n: usize) -> Result<Vec<&'a Value>> {
        let rows = block["statements"].as_array().ok_or(SHAPE)?;
        require(
            rows.len() == n && self.blocks.insert(id(&block["id"])?),
            SHAPE,
        )?;
        rows.iter()
            .map(|s| {
                require(self.statements.insert(id(&s["id"])?), SHAPE)?;
                Ok(&s["kind"])
            })
            .collect()
    }
    fn unwind<'a>(&mut self, op: &'a Value, marker: &str) -> Result<&'a Value> {
        let block = &op["Call"]["on_unwind"];
        require(self.rows(block, 1)?[0] == marker, SHAPE)?;
        Ok(block)
    }
}
fn locals(
    body: &Value,
    regions: usize,
    argc: usize,
    types: &[Value],
    immutable: &[usize],
) -> Result<()> {
    let slots = body["locals"]["locals"].as_array().ok_or(SHAPE)?;
    require(
        body["bound_body_regions"] == regions
            && body["locals"]["arg_count"] == argc
            && slots.len() == types.len()
            && slots.iter().enumerate().all(|(i, s)| {
                s["index"] == i
                    && s["ty"] == types[i]
                    && s["mutable"] == !immutable.contains(&i)
                    && s["borrowck_constraints"] == json!([])
                    && s.get("drop_flag_for") == Some(&Value::Null)
            }),
        SHAPE,
    )
}

struct Table<'a> {
    source: &'a l::Source,
    array: Value,
    extent: Value,
    length: usize,
    unit: &'a Value,
    copy_byte: Value,
    copy_size: Value,
}

pub(super) fn check(
    source: &l::Source,
    root: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Option<Vec<u8>>> {
    let body = &root.body["Structured"];
    let read = &body["body"]["statements"][2]["kind"]["Assign"][1]["Use"][0]["Read"];
    let Some(global_id) = read["kind"]["Global"]["id"].as_u64() else {
        return Ok(None);
    };
    let ty = &read["ty"]["Untagged"];
    let borrowed = ty["Ref"].is_array();
    let array = if borrowed {
        &ty["Ref"][1]["Untagged"]
    } else {
        ty
    };
    if array["Array"][0] != byte() || root.signature["output"] != byte() {
        return Ok(None);
    }
    scalar_function(source, root)?;
    require(
        root.item_meta.attr_info.public && !records.storage_plans.contains_key(&root.def_id),
        SHAPE,
    )?;
    let length = array["Array"][1]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
        .as_str()
        .and_then(|v| v.parse::<usize>().ok())
        .ok_or(SHAPE)?;
    require((1..=LIMIT).contains(&length), SHAPE)?;
    let extent = literal("Usize", length);
    let array = json!({"Untagged":{"Array":[byte(),extent,null]}});
    let global_id = usize::try_from(global_id).map_err(|_| INIT)?;
    let global = source
        .translated
        .global_decls
        .get(global_id)
        .and_then(Option::as_ref)
        .ok_or(INIT)?;
    let expected = if borrowed {
        reference(json!("Static"), &array, "Shared")
    } else {
        array.clone()
    };
    require(
        global.def_id == global_id && global.global_kind == "NamedConst" && global.ty == expected,
        INIT,
    )?;
    let init = const_items::initializer(&source.translated, global).map_err(|_| INIT)?;
    require(
        init.item_meta.is_local
            && init.item_meta.has_errors == Some(false)
            && init.item_meta.opacity == "Transparent"
            && init.def_id != root.def_id,
        INIT,
    )?;
    let unit = &global.ptr_metadata["Untagged"]["ty"];
    require(external_remove::canonical_unit(source, unit), INIT)?;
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
    table.read(body, global, borrowed, records)?;
    let initializer = &init.body["Structured"];
    let values = match (
        borrowed,
        initializer["body"]["statements"].as_array().map(Vec::len),
    ) {
        (true, Some(20)) => table.filled(initializer, records)?,
        (true, Some(5)) | (false, Some(3)) => table.literals(initializer, borrowed)?,
        _ => return Err(INIT.into()),
    };
    Ok(Some(values))
}

impl Table<'_> {
    fn read(
        &self,
        body: &Value,
        global: &l::GlobalDeclaration,
        borrowed: bool,
        records: &RecordContext<'_>,
    ) -> Result<()> {
        let ty = if borrowed {
            local_ref(1, &self.array)
        } else {
            self.array.clone()
        };
        let types = [
            byte(),
            byte(),
            ty,
            size(),
            byte(),
            reference(json!("Erased"), &self.array, "Shared"),
            reference(json!("Erased"), &byte(), "Shared"),
        ];
        locals(body, if borrowed { 2 } else { 0 }, 1, &types, &[1, 3])?;
        let l = |i: usize| raw_local(i, &types[i]);
        let set = |i: usize, v: Value| json!({"Assign":[l(i),v]});
        let mut seen = Seen::default();
        let rows = seen.rows(&body["body"], 20)?;
        let lookup =
            fixed_array::target(self.source, &records.byte_intrinsics, &byte(), &self.extent)?;
        witnesses::index(self, &lookup, false)?;
        let unwind = seen.unwind(rows[12], "UndefinedBehavior")?;
        let place = if borrowed {
            deref(l(2), &self.array)
        } else {
            l(2)
        };
        let expected = [
            live(0),
            live(2),
            set(
                2,
                use_(
                    json!({"Read":{"kind":{"Global":{"id":global.def_id,"generics":args()}},"ty":global.ty}}),
                ),
            ),
            live(3),
            live(4),
            set(4, use_(json!({"Copy":[l(1),self.copy_byte]}))),
            set(
                3,
                json!({"UnaryOp":[{"Cast":size()["Untagged"]},{"Move":l(4)}]}),
            ),
            dead(4),
            json!({"Borrowck":{"FakeRead":place}}),
            live(5),
            set(5, borrow(place, "Shared", self.unit)),
            live(6),
            json!({"Call":{"call":{"func":lookup,"args":[{"Move":l(5)},{"Copy":[l(3),self.copy_size]}],"safety":"Inherit"},"dest":l(6),"on_unwind":unwind}}),
            set(
                0,
                use_(json!({"Copy":[deref(l(6),&byte()),self.copy_byte]})),
            ),
            dead(3),
            dead(2),
            dead(1),
            dead(6),
            dead(5),
            json!("Return"),
        ];
        require(rows.into_iter().eq(expected.iter()), SHAPE)
    }

    fn literals(&self, body: &Value, borrowed: bool) -> Result<Vec<u8>> {
        let mut seen = Seen::default();
        let rows = seen.rows(&body["body"], if borrowed { 5 } else { 3 })?;
        let (slot, ty) = if borrowed {
            (1, vec![local_ref(1, &self.array), self.array.clone()])
        } else {
            (0, vec![self.array.clone()])
        };
        locals(body, if borrowed { 3 } else { 0 }, 0, &ty, &[])?;
        let ops = &rows[slot + 1]["Assign"][1]["Aggregate"][1];
        let items = ops.as_array().ok_or(INIT)?;
        let loc = raw_local(slot, &self.array);
        require(
            items.len() == self.length
                && rows[0] == &live(0)
                && rows.last() == Some(&&json!("Return"))
                && rows[slot + 1]
                    == &json!({"Assign":[loc,{"Aggregate":[self.array["Untagged"],ops]}]})
                && (!borrowed
                    || (rows[1] == &live(1)
                        && rows[3]
                            == &json!({"Assign":[raw_local(0,&ty[0]),borrow(loc,"Shared",self.unit)]}))),
            INIT,
        )?;
        items.iter().map(parse_byte).collect()
    }

    /// Recognize a private array initialized by evaluating f(i as u8) for
    /// each i in [0,N). Every index is written exactly once before the copy.
    fn filled(&self, body: &Value, records: &RecordContext<'_>) -> Result<Vec<u8>> {
        let types = [
            local_ref(1, &self.array),
            local_ref(2, &self.array),
            self.array.clone(),
            self.array.clone(),
            size(),
            boolean(),
            size(),
            byte(),
            byte(),
            size(),
            size(),
            size(),
            reference(json!("Erased"), &self.array, "Mut"),
            reference(json!("Erased"), &byte(), "Mut"),
        ];
        locals(body, 3, 0, &types, &[1, 2, 10])?;
        let l = |i: usize| raw_local(i, &types[i]);
        let set = |i: usize, v: Value| json!({"Assign":[l(i),v]});
        let mut seen = Seen::default();
        let rows = seen.rows(&body["body"], 20)?;
        let loop_body = &rows[10]["Loop"];
        let head = seen.rows(loop_body, 5)?;
        let branches = &head[4]["Switch"]["branches"];
        let step = seen.rows(&branches[0], 23)?;
        require(
            branches.as_array().is_some_and(|b| b.len() == 2)
                && seen.rows(&branches[1], 1)?[0] == &json!({"Break":0}),
            LOOP,
        )?;
        let (repeat, copy) = witnesses::array(self)?;
        let fill = &rows[5]["Call"]["call"]["args"][0];
        parse_byte(fill)?;
        let abort = seen.unwind(rows[5], "UndefinedBehavior")?;
        let expected = [
            live(0),
            live(11),
            live(1),
            live(2),
            live(3),
            json!({"Call":{"call":{"func":repeat,"args":[fill],"safety":"Inherit"},"dest":l(3),"on_unwind":abort}}),
            json!({"Borrowck":{"FakeRead":l(3)}}),
            live(4),
            set(4, use_(json!({"Const":literal("Usize",0)}))),
            json!({"Borrowck":{"FakeRead":l(4)}}),
            json!({"Loop":loop_body}),
            dead(6),
            dead(5),
            set(2, use_(json!({"Copy":[l(3),copy]}))),
            dead(4),
            dead(3),
            set(1, borrow(l(2), "Shared", self.unit)),
            set(0, borrow(deref(l(1), &self.array), "Shared", self.unit)),
            dead(1),
            json!("Return"),
        ];
        require(rows.into_iter().eq(expected.iter()), LOOP)?;
        let index = json!({"Copy":[l(4),self.copy_size]});
        let expected = [
            live(5),
            live(6),
            set(6, use_(index.clone())),
            set(
                5,
                json!({"BinaryOp":["Lt",{"Move":l(6)},{"Const":self.extent}]}),
            ),
            json!({"Switch":{"data":{"scrutinee":{"Value":{"Move":l(5)}},"branches":[[{"Untagged":{"kind":{"Bool":false},"ty":boolean()}},1]],"fallback":0},"branches":branches}}),
        ];
        require(head.into_iter().eq(expected.iter()), LOOP)?;
        let fun = id(&step[7]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"])?;
        let helper = seen.unwind(step[7], "UnwindResume")?;
        let mutate = seen.unwind(step[15], "UndefinedBehavior")?;
        let target = fixed_array::mutable_target(
            self.source,
            &records.byte_intrinsics,
            &byte(),
            &self.extent,
        )?;
        witnesses::index(self, &target, true)?;
        let expected = [
            dead(6),
            live(7),
            live(8),
            live(9),
            set(9, use_(index.clone())),
            set(
                8,
                json!({"UnaryOp":[{"Cast":byte()["Untagged"]},{"Move":l(9)}]}),
            ),
            dead(9),
            json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":fun},"generics":args()}},"args":[{"Move":l(8)}],"safety":"Inherit"},"dest":l(7),"on_unwind":helper}}),
            dead(8),
            live(10),
            set(10, use_(index.clone())),
            json!({"Borrowck":{"FakeRead":l(3)}}),
            live(12),
            set(12, borrow(l(3), "Mut", self.unit)),
            live(13),
            json!({"Call":{"call":{"func":target,"args":[{"Move":l(12)},{"Copy":[l(10),self.copy_size]}],"safety":"Inherit"},"dest":l(13),"on_unwind":mutate}}),
            json!({"Assign":[deref(l(13),&byte()),use_(json!({"Move":l(7)}))]}),
            dead(7),
            dead(10),
            set(
                11,
                json!({"BinaryOp":[{"Add":"Panic"},index,{"Const":literal("Usize",1)}]}),
            ),
            set(4, use_(json!({"Move":l(11)}))),
            dead(5),
            json!({"Continue":0}),
        ];
        require(step.into_iter().eq(expected.iter()), LOOP)?;
        helper::evaluate(self, fun, records)
    }
}
