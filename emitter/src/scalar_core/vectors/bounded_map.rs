//! Source witness for one closed, ordered traversal from a shared Vec
//! field into one fresh owned local Vec. This module grants no admission and
//! does not discharge the input provenance or attach a runtime length bound.
use super::{Intrinsics, Result, l, projected_push::Site, push_intrinsic};
use crate::scalar_core::owned_text;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
mod cleanup;
pub(crate) mod conditional_map;
pub(crate) mod indexed_removal;
pub(crate) mod live_snapshot;
pub(crate) mod live_view;
pub(crate) mod observations;
pub(crate) mod set_all;
use cleanup::Drops;

const SHAPE: &str = "bounded Vec traversal source shape mismatch";
const FLOW: &str = "bounded Vec traversal data flow mismatch";
const CLEANUP: &str = "bounded Vec traversal original cleanup mismatch";

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Premise {
    pub(crate) input_parameter: l::Id,
    pub(crate) input_field: usize,
    pub(crate) maximum_length: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FieldRead {
    pub(crate) site: Site,
    pub(crate) field: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) pointer_width: core_ir::PointerWidth,
    /// Receiver local and ordinal of the separately captured Vec field.
    pub(crate) input: (l::Id, usize),
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) saved_task: l::Id,
    pub(crate) snapshot: l::Id,
    pub(crate) output: l::Id,
    pub(crate) counter: l::Id,
    pub(crate) traversal: Site,
    pub(crate) initializer: Site,
    pub(crate) guard_copy: Site,
    pub(crate) guard_cast: Site,
    pub(crate) length_loan: Site,
    pub(crate) length: Site,
    pub(crate) comparison: Site,
    pub(crate) guard: Site,
    pub(crate) index_loan: Site,
    pub(crate) index_copy: Site,
    pub(crate) index_cast: Site,
    pub(crate) element_loan: Site,
    pub(crate) index: Site,
    /// In source order. Title observation is the original shared field loan.
    pub(crate) row_fields: [FieldRead; 3],
    pub(crate) title_loan: Site,
    pub(crate) title_view: Site,
    pub(crate) row: Site,
    pub(crate) drop_title: Site,
    pub(crate) snapshot_version: Site,
    pub(crate) version_declaration: l::Id,
    pub(crate) version_value: u32,
    pub(crate) next_id: FieldRead,
    pub(crate) result: Site,
    pub(crate) drop_moved: Site,
    pub(crate) drop_output: Site,
    pub(crate) title_copy: Site,
    pub(crate) reservation: Site,
    pub(crate) append: Site,
    pub(crate) increment: Site,
    pub(crate) advance: Site,
    pub(crate) terminal_move: Site,
}

struct Source<'a> {
    crate_: &'a l::Source,
    vectors: &'a Intrinsics,
    text: &'a owned_text::Intrinsics,
    locals: BTreeMap<l::Id, &'a Value>,
    regions: u64,
}

type Row<'a> = (usize, &'a Value);

pub(crate) fn check(
    source: &l::Source,
    declaration: &l::Declaration,
    vectors: &Intrinsics,
    text: &owned_text::Intrinsics,
) -> Result<Witness> {
    let context = Source::check_parameter(source, declaration, vectors, text)?;
    let pointer_width = source.translated.pointer_width()?;
    let body = &declaration.body["Structured"];
    let root = activity(&body["body"])?;
    let [
        new,
        zero,
        loop_,
        version,
        read_version,
        move_vec,
        finish,
        drop_moved,
        drop_vec,
        return_,
    ] = root.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let new_call = call(*new)?;
    let output = local(&kind(*new)["Call"]["dest"])?;
    let output_ty = context.locals.get(&output).copied().ok_or(SHAPE)?;
    let element = context.vector_element(output_ty)?;
    require(output > 1 && vectors.matches_new_call(&new_call)?)?;
    let (counter, init) = assign(*zero)?;
    let counter = local(counter)?;
    require(
        u32_type(context.locals.get(&counter).copied().ok_or(SHAPE)?)
            && constant(operand(init, "Use")?, "0"),
    )?;

    let raw_loop = &kind(*loop_)["Loop"];
    let steps = activity(raw_loop)?;
    let [
        guard_copy,
        guard_cast,
        length_loan,
        length_call,
        compare,
        branch,
        index_loan,
        index_copy,
        index_cast,
        index_call,
        item_loan,
        reserve,
        read_id,
        read_flag,
        title_loan,
        view,
        copy_title,
        construct,
        drop_title,
        append,
        increment,
        advance,
        backedge,
    ] = steps.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let length_borrow = context.borrow(*length_loan, "Shared")?;
    let indexed_borrow = context.borrow(*index_loan, "Shared")?;
    let input = field_of(&length_borrow["place"], 1)?;
    require(length_borrow["place"] == indexed_borrow["place"])?;
    let input_ty = &length_borrow["place"]["ty"];
    let input_element = context.vector_element(input_ty)?;
    let length_result = context.method(*length_call, &[assign(*length_loan)?.0])?;
    require(vectors.validate_len_call(&call(*length_call)?)?)?;
    let guard_index = cast_counter(*guard_copy, *guard_cast, counter)?;
    let actual_index = cast_counter(*index_copy, *index_cast, counter)?;
    let (condition, comparator) = assign(*compare)?;
    require(
        condition["ty"] == json!({"Untagged":{"Scalar":"Bool"}})
            && comparator
                == &json!({"BinaryOp":["Lt", as_move(guard_index), as_move(length_result)]}),
    )?;
    let raw_switch = &kind(*branch)["Switch"];
    require(
        raw_switch["data"]
            == json!({
                "scrutinee":{"Value":as_move(condition)},
                "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":{"Untagged":{"Scalar":"Bool"}}}},1]],
                "fallback":0
            }),
    )?;
    let branches = array(&raw_switch["branches"])?;
    require(matches!(branches, [yes, no]
        if array(&yes["statements"]).is_ok_and(|rows| rows.is_empty())
            && array(&no["statements"]).is_ok_and(|rows| matches!(rows,[only] if only["kind"]==json!({"Break":0})))))?;
    require(kind(*backedge) == &json!({"Continue":0}))?;

    let raw_index = &kind(*index_call)["Call"];
    let indexed_arg = assign(*index_loan)?.0;
    require(
        raw_index["call"]["args"] == json!([as_move(indexed_arg), as_move(actual_index)])
            && vectors.validate_wire_index(&call(*index_call)?)?,
    )?;
    context.call_region(*index_call)?;
    let item = &raw_index["dest"];
    let view_ref = assign(*item_loan)?.0;
    let borrowed_item = context.borrow(*item_loan, "Shared")?;
    require(
        deref_of(&borrowed_item["place"], local(item)?)
            && borrowed_item["place"]["ty"] == input_element,
    )?;

    let reservation = context.borrow(*reserve, "TwoPhaseMut")?;
    require(local(&reservation["place"])? == output)?;
    let output_loan = assign(*reserve)?.0;
    let item_slot = local(view_ref)?;
    let (id_dest, id_field) = copy_field(*read_id, item_slot)?;
    let (flag_dest, flag_field) = copy_field(*read_flag, item_slot)?;
    let title_borrow = context.borrow(*title_loan, "Shared")?;
    let title_field = field_of(&title_borrow["place"], item_slot)?;
    require(
        BTreeSet::from([id_field, flag_field, title_field]).len() == 3
            && u32_type(&id_dest["ty"])
            && flag_dest["ty"] == json!({"Untagged":{"Scalar":"Bool"}})
            && text.is_string(parsed_type(&title_borrow["place"]["ty"])?.get()),
    )?;

    let viewed = context.method(*view, &[assign(*title_loan)?.0])?;
    require(text.validate_as_str_call(&call(*view)?, true)?)?;
    let title = context.method(*copy_title, &[viewed])?;
    require(
        text.validate_from_str_call(&call(*copy_title)?, true)?
            && text.is_string(parsed_type(&title["ty"])?.get()),
    )?;
    let record = context.product(*construct, &[id_dest, flag_dest, title])?;
    require(record["ty"] == element)?;
    let push = call(*append)?;
    require(
        vectors.validate_push_call(&push)?
            && kind(*append)["Call"]["call"]["args"]
                == json!([as_move(output_loan), as_move(record)]),
    )?;
    context.call_region(*append)?;
    push_intrinsic::check_borrow(
        &serde_json::from_value(reservation.clone()).map_err(|_| FLOW)?,
        push.dest.ty.get(),
    )?;

    let (advanced, add) = assign(*increment)?;
    require(
        u32_type(&advanced["ty"])
            && add["BinaryOp"][0] == json!({"Add":"Panic"})
            && add["BinaryOp"][1]["Copy"][0]
                == local_place(counter, context.locals.get(&counter).copied().ok_or(SHAPE)?)
            && constant(&add["BinaryOp"][2], "1")
            && move_to(*advance)? == (counter, local(advanced)?),
    )?;

    let (version_result, version_declaration, version_value) = context.constant_call(*version)?;
    let (next_id, next_id_field) = copy_field(*read_version, 1)?;
    require(u32_type(&next_id["ty"]))?;
    let (moved, from) = move_to(*move_vec)?;
    require(
        from == output
            && moved != output
            && local(context.product(
                *finish,
                &[version_result, next_id, &local_place(moved, output_ty)],
            )?)? == 0
            && kind(*return_) == "Return",
    )?;

    // Explicit, unique roles prevent two type-compatible intermediate names
    // from becoming an unproved alias or a different reaching definition.
    let roles = [
        local(kind(*zero)["Assign"].get(0).ok_or(SHAPE)?)?,
        output,
        local(guard_index)?,
        local(actual_index)?,
        local(length_result)?,
        local(condition)?,
        local(item)?,
        item_slot,
        local(output_loan)?,
        local(id_dest)?,
        local(flag_dest)?,
        local(title)?,
        local(viewed)?,
        local(record)?,
        local(advanced)?,
        moved,
        local(version_result)?,
        local(next_id)?,
        local(assign(*guard_copy)?.0)?,
        local(assign(*index_copy)?.0)?,
        local(assign(*length_loan)?.0)?,
        local(assign(*index_loan)?.0)?,
        local(assign(*title_loan)?.0)?,
        local(&kind(*append)["Call"]["dest"])?,
    ];
    require(roles.iter().all(|&id| id > 1) && BTreeSet::from(roles).len() == roles.len())?;

    let drops = Drops::new(
        &context,
        output,
        local(title)?,
        local(record)?,
        local(advanced)?,
    )?;
    drops.edge(*new, &[])?;
    for row in [length_call, index_call, view, copy_title, version] {
        drops.edge(*row, &[output])?;
    }
    drops.edge(*append, &[local(record)?, output])?;
    drops.normal(*drop_title, local(title)?, &[local(record)?, output])?;
    drops.normal(*drop_moved, moved, &[output])?;
    drops.normal(*drop_vec, output, &[])?;
    context.lifetimes(&body["body"], loop_.0, branch.0, false)?;

    Ok(Witness {
        pointer_width,
        input: (1, input),
        model: nominal(context.reference(context.locals[&1], "Shared")?.1)?,
        task: nominal(&input_element)?,
        saved_task: nominal(&element)?,
        snapshot: nominal(context.locals[&0])?,
        output,
        counter,
        traversal: site(*loop_)?,
        initializer: site(*new)?,
        guard_copy: site(*guard_copy)?,
        guard_cast: site(*guard_cast)?,
        length_loan: site(*length_loan)?,
        length: site(*length_call)?,
        comparison: site(*compare)?,
        guard: site(*branch)?,
        index_loan: site(*index_loan)?,
        index_copy: site(*index_copy)?,
        index_cast: site(*index_cast)?,
        element_loan: site(*item_loan)?,
        index: site(*index_call)?,
        row_fields: [
            FieldRead {
                site: site(*read_id)?,
                field: id_field,
            },
            FieldRead {
                site: site(*read_flag)?,
                field: flag_field,
            },
            FieldRead {
                site: site(*title_loan)?,
                field: title_field,
            },
        ],
        title_loan: site(*title_loan)?,
        title_view: site(*view)?,
        row: site(*construct)?,
        drop_title: site(*drop_title)?,
        snapshot_version: site(*version)?,
        version_declaration,
        version_value,
        next_id: FieldRead {
            site: site(*read_version)?,
            field: next_id_field,
        },
        result: site(*finish)?,
        drop_moved: site(*drop_moved)?,
        drop_output: site(*drop_vec)?,
        title_copy: site(*copy_title)?,
        reservation: site(*reserve)?,
        append: site(*append)?,
        increment: site(*increment)?,
        advance: site(*advance)?,
        terminal_move: site(*move_vec)?,
    })
}

fn require(condition: bool) -> Result<()> {
    condition.then_some(()).ok_or_else(|| FLOW.into())
}

fn array(value: &Value) -> Result<&[Value]> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| SHAPE.into())
}

fn id(value: &Value) -> Result<l::Id> {
    value
        .as_u64()
        .and_then(|n| n.try_into().ok())
        .ok_or_else(|| SHAPE.into())
}

fn nominal(ty: &Value) -> Result<l::Id> {
    id(&ty["Untagged"]["Adt"]["id"])
}

fn local(place: &Value) -> Result<l::Id> {
    id(&place["kind"]["Local"])
}

fn local_place(local: l::Id, ty: &Value) -> Value {
    json!({"kind":{"Local":local},"ty":ty})
}

fn kind((_, row): Row<'_>) -> &Value {
    &row["kind"]
}

fn site((position, row): Row<'_>) -> Result<Site> {
    Ok(Site {
        position,
        statement_id: id(&row["id"])?,
    })
}

fn activity(block: &Value) -> Result<Vec<Row<'_>>> {
    Ok(array(&block["statements"])?
        .iter()
        .enumerate()
        .filter(|(_, row)| {
            let kind = &row["kind"];
            !["StorageLive", "StorageDead", "Borrowck"]
                .iter()
                .any(|key| kind.get(*key).is_some())
        })
        .collect())
}

fn check_statement_ids(block: &Value, ids: &mut BTreeSet<l::Id>) -> Result<()> {
    for row in array(&block["statements"])? {
        if !ids.insert(id(&row["id"])?) {
            return Err("bounded Vec traversal repeats an original statement identity".into());
        }
        let kind = &row["kind"];
        if !kind.is_string() && kind.as_object().is_none_or(|tag| tag.len() != 1) {
            return Err(SHAPE.into());
        }
        for branch in kind["Switch"]["branches"].as_array().into_iter().flatten() {
            check_statement_ids(branch, ids)?;
        }
        if let Some(loop_) = kind.get("Loop") {
            check_statement_ids(loop_, ids)?;
        }
        for call in ["Call", "Drop"] {
            if let Some(cleanup) = kind[call].get("on_unwind") {
                check_statement_ids(cleanup, ids)?;
            }
        }
    }
    Ok(())
}

fn call(row: Row<'_>) -> Result<l::CallStatement> {
    serde_json::from_value(kind(row)["Call"].clone()).map_err(|_| SHAPE.into())
}

fn parsed_type(raw: &Value) -> Result<l::Untagged<l::Type>> {
    serde_json::from_value(raw.clone()).map_err(|_| SHAPE.into())
}

fn assign(row: Row<'_>) -> Result<(&Value, &Value)> {
    let [dest, value] = array(&kind(row)["Assign"])? else {
        return Err(SHAPE.into());
    };
    Ok((dest, value))
}

fn operand<'a>(value: &'a Value, tag: &str) -> Result<&'a Value> {
    let [operand, mode] = array(&value[tag])? else {
        return Err(SHAPE.into());
    };
    require(mode == "Yes")?;
    Ok(operand)
}

fn as_move(place: &Value) -> Value {
    json!({"Move":place})
}

fn move_to(row: Row<'_>) -> Result<(l::Id, l::Id)> {
    let (destination, assignment) = assign(row)?;
    Ok((
        local(destination)?,
        local(&operand(assignment, "Use")?["Move"])?,
    ))
}

fn u32_type(ty: &Value) -> bool {
    ty == &json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}

fn constant(value: &Value, decimal: &str) -> bool {
    let c = &value["Const"]["Untagged"];
    c["kind"] == json!({"Integer":{"Unsigned":["U32",decimal]}}) && u32_type(&c["ty"])
}

fn cast_counter<'a>(copy: Row<'a>, cast: Row<'a>, counter: l::Id) -> Result<&'a Value> {
    let (temporary, copy) = assign(copy)?;
    let source = &operand(copy, "Use")?["Copy"][0];
    let (dest, cast) = assign(cast)?;
    require(
        local(source)? == counter
            && u32_type(&source["ty"])
            && u32_type(&temporary["ty"])
            && cast
                == &json!({"UnaryOp":[{"Cast":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}},as_move(temporary)]})
            && dest["ty"] == json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}),
    )?;
    Ok(dest)
}

fn deref_of(place: &Value, owner: l::Id) -> bool {
    place["kind"]["Projection"].as_array().is_some_and(|projection| {
        matches!(projection.as_slice(), [base, selector] if selector=="Deref" && local(base)==Ok(owner))
    })
}

fn field_of(place: &Value, owner: l::Id) -> Result<usize> {
    let [base, projection] = array(&place["kind"]["Projection"])? else {
        return Err(FLOW.into());
    };
    let [variant, index] = array(&projection["Field"])? else {
        return Err(FLOW.into());
    };
    require(variant.is_null() && deref_of(base, owner))?;
    id(index)
}

fn copy_field(row: Row<'_>, owner: l::Id) -> Result<(&Value, usize)> {
    let (dest, assignment) = assign(row)?;
    let copy = &operand(assignment, "Use")?["Copy"][0];
    require(copy["ty"] == dest["ty"])?;
    Ok((dest, field_of(copy, owner)?))
}

impl<'a> Source<'a> {
    fn check_parameter(
        source: &'a l::Source,
        declaration: &'a l::Declaration,
        vectors: &'a Intrinsics,
        text: &'a owned_text::Intrinsics,
    ) -> Result<Self> {
        if source.has_errors
            || source.charon_version != "0.1.343"
            || source.translated.preset != "Aeneas"
        {
            return Err("bounded Vec traversal requires pinned error-free Charon LLBC".into());
        }
        let body = &declaration.body["Structured"];
        let locals = array(&body["locals"]["locals"])?;
        let context = Source {
            crate_: source,
            vectors,
            text,
            locals: locals
                .iter()
                .map(|slot| Ok((id(&slot["index"])?, &slot["ty"])))
                .collect::<Result<_>>()?,
            regions: body["bound_body_regions"].as_u64().ok_or(SHAPE)?,
        };
        let params = &declaration.generics;
        let model = context.locals.get(&1).ok_or(SHAPE)?;
        let result = context.locals.get(&0).ok_or(SHAPE)?;
        let (_, referent) = context.reference(model, "Shared")?;
        if context.locals.len() != locals.len()
            || !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.src != "Normal"
            || params.len() != 6
            || ![
                "types",
                "const_generics",
                "trait_clauses",
                "outlives",
                "trait_type_constraints",
            ]
            .iter()
            .all(|key| params.get(*key).is_some_and(Vec::is_empty))
            || params.get("regions").map(Vec::as_slice)
                != Some(&[json!({
                    "index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true
                })])
            || declaration.signature
                != json!({
                    "abi":"Rust","is_unsafe":false,"is_variadic":false,
                    "inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}}, referent,"Shared"]}}],
                    "output":result
                })
            || body["locals"]["arg_count"] != 1
        {
            return Err(SHAPE.into());
        }
        context.fields(referent)?;
        context.check_places(&body["body"]["statements"])?;
        check_statement_ids(&body["body"], &mut BTreeSet::new())?;
        Ok(context)
    }
}

impl Source<'_> {
    fn vector_element(&self, ty: &Value) -> Result<Value> {
        if self.vectors.element(parsed_type(ty)?.get())?.is_none() {
            return Err(FLOW.into());
        }
        Ok(ty["Untagged"]["Adt"]["generics"]["types"][0].clone())
    }

    fn reference<'a>(&self, ty: &'a Value, mutability: &str) -> Result<(&'a Value, &'a Value)> {
        let [region, inner, access] = array(&ty["Untagged"]["Ref"])? else {
            return Err(FLOW.into());
        };
        require(access == mutability && self.body_region(region))?;
        Ok((region, inner))
    }

    fn body_region(&self, region: &Value) -> bool {
        region.as_object().is_some_and(|r| r.len() == 1)
            && region["Body"].as_u64().is_some_and(|n| n < self.regions)
    }

    fn call_region(&self, row: Row<'_>) -> Result<()> {
        let [region] = array(&kind(row)["Call"]["call"]["func"]["Regular"]["generics"]["regions"])?
        else {
            return Err(FLOW.into());
        };
        require(self.body_region(region))
    }

    fn fields(&self, ty: &Value) -> Result<&[Value]> {
        let adt = &ty["Untagged"]["Adt"];
        let record = id(&adt["id"])?;
        require(
            adt["builtin"].is_null()
                && adt["generics"]
                    == json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]}),
        )?;
        let mut matching = self
            .crate_
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|d| d.def_id == record);
        let declaration = matching.next().ok_or(SHAPE)?;
        require(
            matching.next().is_none()
                && declaration.item_meta.is_local
                && !declaration.item_meta.is_extern
                && declaration.src == "Normal"
                && declaration.ptr_metadata == "None"
                && declaration.generics.values().all(Vec::is_empty)
                && declaration
                    .kind
                    .as_object()
                    .is_some_and(|object| object.len() == 1),
        )?;
        array(&declaration.kind["Struct"])
    }

    fn check_places(&self, value: &Value) -> Result<()> {
        match value {
            Value::Object(object) => {
                if let (Some(place), Some(ty)) = (object.get("kind"), object.get("ty")) {
                    if let Some(local) = place.get("Local") {
                        require(self.locals.get(&id(local)?) == Some(&ty))?;
                    } else if let Some(projection) = place.get("Projection") {
                        let [base, selector] = array(projection)? else {
                            return Err(FLOW.into());
                        };
                        if selector == "Deref" {
                            let [region, referent, _] = array(&base["ty"]["Untagged"]["Ref"])?
                            else {
                                return Err(FLOW.into());
                            };
                            require(ty == referent && self.body_region(region))?;
                        } else {
                            let [variant, field] = array(&selector["Field"])? else {
                                return Err(FLOW.into());
                            };
                            require(
                                variant.is_null()
                                    && self
                                        .fields(&base["ty"])?
                                        .get(id(field)?)
                                        .is_some_and(|f| &f["ty"] == ty),
                            )?;
                        }
                    } else if place.get("Global").is_some() {
                        return Err(FLOW.into());
                    }
                }
                object
                    .values()
                    .try_for_each(|child| self.check_places(child))
            }
            Value::Array(values) => values.iter().try_for_each(|value| self.check_places(value)),
            _ => Ok(()),
        }
    }

    fn borrow<'a>(&self, row: Row<'a>, kind: &str) -> Result<&'a Value> {
        let (destination, value) = assign(row)?;
        let borrow = &value["Ref"];
        let access = if kind == "Shared" { "Shared" } else { "Mut" };
        let (_, referent) = self.reference(&destination["ty"], access)?;
        let parsed: l::Borrow = serde_json::from_value(borrow.clone()).map_err(|_| FLOW)?;
        crate::llbc_storage_plan::validate_unit_metadata(&parsed)?;
        require(borrow["kind"] == kind && &borrow["place"]["ty"] == referent)?;
        Ok(borrow)
    }

    fn method<'a>(&self, row: Row<'a>, arguments: &[&Value]) -> Result<&'a Value> {
        let call = &kind(row)["Call"];
        self.call_region(row)?;
        require(
            call["call"]["args"]
                == json!(
                    arguments
                        .iter()
                        .map(|place| as_move(place))
                        .collect::<Vec<_>>()
                ),
        )?;
        Ok(&call["dest"])
    }

    fn product<'a>(&self, row: Row<'a>, moves: &[&Value]) -> Result<&'a Value> {
        let (destination, value) = assign(row)?;
        let [kind, operands] = array(&value["Aggregate"])? else {
            return Err(FLOW.into());
        };
        let fields = self.fields(&destination["ty"])?;
        require(
            kind == &json!({"Adt":[destination["ty"]["Untagged"]["Adt"],null,null]})
                && *operands == json!(moves.iter().map(|place| as_move(place)).collect::<Vec<_>>())
                && fields.len() == moves.len()
                && fields
                    .iter()
                    .zip(moves)
                    .all(|(field, place)| field["ty"] == place["ty"]),
        )?;
        Ok(destination)
    }

    fn constant_call<'a>(&self, row: Row<'a>) -> Result<(&'a Value, l::Id, u32)> {
        let call = &kind(row)["Call"];
        let function = &call["call"]["func"]["Regular"];
        let target = id(&function["kind"]["Fun"])?;
        let mut matching = self
            .crate_
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|d| d.def_id == target);
        let declaration = matching.next().ok_or(SHAPE)?;
        let return_type = &call["dest"]["ty"];
        let body = &declaration.body["Structured"];
        let work = activity(&body["body"])?;
        let [initialize, return_] = work.as_slice() else {
            return Err(FLOW.into());
        };
        let (destination, assigned) = assign(*initialize)?;
        let value = operand(assigned, "Use")?;
        let decimal = value["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .ok_or(FLOW)?;
        let version = decimal.parse::<u32>().map_err(|_| FLOW)?;
        require(
            matching.next().is_none()
                && declaration.item_meta.is_local
                && !declaration.item_meta.is_extern
                && declaration.src == "Normal"
                && declaration.generics.values().all(Vec::is_empty)
                && declaration.signature
                    == json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,"inputs":[],"output":return_type})
                && body["locals"]["arg_count"] == 0
                && call["call"]
                    == json!({"func":{"Regular":{"kind":{"Fun":target},"generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}}},"safety":"Inherit","args":[]})
                && u32_type(return_type)
                && destination == &local_place(0, return_type)
                && constant(value, decimal)
                && kind(*return_) == "Return",
        )?;
        Ok((&call["dest"], target, version))
    }

    fn lifetimes(
        &self,
        block: &Value,
        loop_position: usize,
        guard_position: usize,
        conditional: bool,
    ) -> Result<()> {
        let rows = array(&block["statements"])?;
        let loop_rows = array(&rows[loop_position]["kind"]["Loop"]["statements"])?;
        let mut entry = BTreeSet::from([1]);
        self.lifetime_segment(&rows[..loop_position], &mut entry, conditional)?;
        let mut at_guard = entry.clone();
        self.lifetime_segment(&loop_rows[..guard_position], &mut at_guard, conditional)?;
        require(places_live(
            &loop_rows[guard_position]["kind"]["Switch"]["data"],
            &at_guard,
        ))?;
        let mut backedge = at_guard.clone();
        self.lifetime_segment(&loop_rows[guard_position + 1..], &mut backedge, conditional)?;
        require(backedge == entry)?;
        self.lifetime_segment(&rows[loop_position + 1..], &mut at_guard, conditional)?;
        require(at_guard == BTreeSet::from([0]))
    }

    fn lifetime_segment(
        &self,
        rows: &[Value],
        live: &mut BTreeSet<l::Id>,
        conditional: bool,
    ) -> Result<()> {
        let mut used = if conditional {
            live.clone()
        } else {
            BTreeSet::new()
        };
        for row in rows {
            let kind = &row["kind"];
            if let Some(local) = kind.get("StorageLive") {
                let local = id(local)?;
                require(
                    self.locals.contains_key(&local)
                        && live.insert(local)
                        && (!conditional || used.insert(local)),
                )?;
            } else if let Some(local) = kind.get("StorageDead") {
                require(live.remove(&id(local)?))?;
            } else if conditional && let Some(branch) = kind.get("Switch") {
                require(places_live(&branch["data"], live))?;
                for arm in array(&branch["branches"])? {
                    let mut arm_live = live.clone();
                    self.lifetime_segment(array(&arm["statements"])?, &mut arm_live, true)?;
                    require(arm_live == *live)?;
                }
            } else {
                require(places_live(kind, live))?;
                if let Some(marker) = kind.get("Borrowck") {
                    require(
                        local(&marker["FakeRead"]).is_ok()
                            && (!conditional || marker.as_object().is_some_and(|m| m.len() == 1)),
                    )?;
                }
            }
        }
        Ok(())
    }
}

fn places_live(value: &Value, live: &BTreeSet<l::Id>) -> bool {
    match value {
        Value::Array(values) => values.iter().all(|value| places_live(value, live)),
        Value::Object(object) => {
            object
                .get("Local")
                .is_none_or(|value| id(value).is_ok_and(|id| live.contains(&id)))
                && object
                    .iter()
                    .all(|(key, value)| key == "on_unwind" || places_live(value, live))
        }
        _ => true,
    }
}

#[cfg(test)]
mod tests;
