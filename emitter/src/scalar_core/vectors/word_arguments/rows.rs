//! Reuse the scalar vector call, loan and exit witnesses. The extra
//! evidence is an exact field projection, fresh literal or nominal removal.
use super::*;
use crate::scalar_core::{RecordContext, optional_drops, wire_drop};
use core_ir::word_vectors::{Init, Row, RowOp};

fn kind(ty: &Value) -> Option<Element> {
    [Element::U32, Element::Bool]
        .into_iter()
        .find(|e| scalar(*e) == *ty)
}

// One copied scalar argument. Every other field must be a canonical
// literal of exactly its declared type. No evaluation order is discarded.
fn initializer(operand: &Value, field: Element, argument: Element) -> Result<Init> {
    if field == argument && *operand == json!({"Move":slot(5,&scalar(argument))}) {
        return Ok(Init::Argument);
    }
    let k = &operand["Const"]["Untagged"]["kind"];
    let (init, expected) = match field {
        Element::U8 | Element::I32 | Element::F64 => return Err(FLOW.into()),
        Element::Bool => {
            let b = k["Bool"].as_bool().ok_or(FLOW)?;
            (Init::Bool(b), json!({"Bool":b}))
        }
        Element::U32 => {
            let n = k["Integer"]["Unsigned"][1]
                .as_str()
                .and_then(|s| s.parse::<u32>().ok())
                .ok_or(FLOW)?;
            (
                Init::U32(n),
                json!({"Integer":{"Unsigned":["U32",n.to_string()]}}),
            )
        }
    };
    if *operand != json!({"Const":{"Untagged":{"kind":expected,"ty":scalar(field)}}}) {
        return Err(FLOW.into());
    }
    Ok(init)
}

impl Intrinsics {
    fn row_type<'a>(&self, d: &'a l::Declaration) -> Option<&'a Value> {
        let first = &d.signature["inputs"][0]["Untagged"];
        let input = first.get("Ref").map_or(first, |r| &r[1]["Untagged"]);
        let adt = &input["Adt"];
        (adt["id"] == self.vector?).then(|| &adt["generics"]["types"][0])
    }

    pub(crate) fn row_candidate(&self, source: &l::Source, d: &l::Declaration) -> bool {
        self.row_type(d)
            .is_some_and(|t| nominals::product(source, t).is_ok())
            && (kind(&d.signature["output"]).is_some()
                || (d.signature["inputs"][0]["Untagged"]["Ref"][2] == "Mut"
                    && (kind(&d.signature["inputs"][1]).is_some()
                        || self.row_type(d) == Some(&d.signature["output"]))))
    }

    pub(crate) fn row_action(
        &self,
        source: &l::Source,
        d: &l::Declaration,
    ) -> Result<(Element, Action, Row)> {
        let ty = self.row_type(d).ok_or(ROOT)?;
        let (_, raw) = nominals::product(source, ty)?;
        let l::Untagged::Untagged(l::Type::Adt(adt)) =
            serde_json::from_value(ty.clone()).map_err(|_| ROOT)?
        else {
            return Err(ROOT.into());
        };
        let records = RecordContext {
            option_drops: optional_drops::Intrinsics::identify(
                source,
                l::option_schema::identify(source)?,
            )?,
            ..RecordContext::default()
        };
        wire_drop::Releases::require_trivial_element(source, &records, &adt)?;
        let fields = raw
            .iter()
            .map(|f| {
                if f["is_positional"] != false
                    || f["attr_info"]["public"] != true
                    || !f["attr_info"]["rename"].is_null()
                {
                    return Err(ROOT);
                }
                Ok((
                    f["name"].as_str().ok_or(ROOT)?.to_owned(),
                    kind(&f["ty"]).ok_or(ROOT)?,
                ))
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let body = &d.body["Structured"];
        let args = body["locals"]["arg_count"].as_u64().ok_or(ROOT)? as usize;
        let frame = Frame {
            intrinsics: self,
            vector: vector(self.vector.ok_or(ROOT)?, ty.clone()),
            element: ty.clone(),
            args,
        };
        let steps = kinds(&body["body"])?;
        let (element, action, operation) = match args {
            1 if &d.signature["output"] == ty => (
                fields.first().ok_or(ROOT)?.1,
                frame.remove(source, d, &steps, true)?,
                RowOp::Remove,
            ),
            1 => frame.read_row(source, d, &steps, &fields)?,
            2 => frame.push_row(source, d, &steps, &fields)?,
            _ => return Err(ROOT.into()),
        };
        Ok((element, action, Row { fields, operation }))
    }
}

impl Frame<'_> {
    fn read_row(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        s: &[&Value],
        fields: &[(String, Element)],
    ) -> Result<(Element, Action, RowOp)> {
        let [_, _, _, borrow, invoke, _, read, _, drop, _, _] = s else {
            return Err(FLOW.into());
        };
        let unit = &borrow["Assign"][1]["Ref"]["ptr_metadata"]["Const"]["Untagged"]["ty"];
        let projection = &read["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"];
        let field = projection[1]
            .as_u64()
            .and_then(|x| usize::try_from(x).ok())
            .ok_or(FLOW)?;
        let kind = fields.get(field).ok_or(FLOW)?.1;
        let output = scalar(kind);
        let item = loan(&self.element, json!({"Body":1}), "Shared");
        let receiver = loan(&self.vector, json!({"Body":3}), "Shared");
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        check_layout(
            d,
            &[
                output.clone(),
                self.vector.clone(),
                item.clone(),
                receiver.clone(),
            ],
            &[true, false, true, true],
            10,
            nominals::signature(&[&self.vector], &output),
            false,
        )?;
        let row = json!({"kind":{"Projection":[slot(2,&item),"Deref"]},"ty":self.element});
        let selected = json!({"kind":{"Projection":[row,{"Field":[null,field]}]},"ty":output});
        if s != [
            &live(0),
            &live(2),
            &live(3),
            &borrowed(slot(3, &receiver), slot(1, &self.vector), "Shared", unit),
            *invoke,
            &dead(3),
            &copied(slot(0, &output), selected, &witness(source, kind)?),
            &dead(2),
            *drop,
            &dead(1),
            &json!("Return"),
        ] {
            return Err(FLOW.into());
        }
        self.release(drop, 9, false)?;
        let action = self.index_call(
            invoke,
            false,
            IndexOperand::Literal,
            slot(3, &receiver),
            slot(2, &item),
        )?;
        Ok((kind, action, RowOp::Field(field)))
    }

    fn push_row(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        s: &[&Value],
        fields: &[(String, Element)],
    ) -> Result<(Element, Action, RowOp)> {
        let [_, _, _, _, _, _, aggregate, _, invoke, _, _, _, _, _] = s else {
            return Err(FLOW.into());
        };
        let unit = &d.signature["output"];
        if !canonical_unit(source, unit) {
            return Err(ROOT.into());
        }
        let argument = &d.signature["inputs"][1];
        let kind = kind(argument).ok_or(ROOT)?;
        let input = loan(&self.vector, json!({"Var":{"Free":0}}), "Mut");
        let local = loan(&self.vector, json!({"Body":1}), "Mut");
        let receiver = loan(&self.vector, json!({"Body":2}), "Mut");
        check_layout(
            d,
            &[
                unit.clone(),
                local.clone(),
                argument.clone(),
                receiver.clone(),
                self.element.clone(),
                argument.clone(),
            ],
            &[true, false, false, true, true, true],
            7,
            nominals::signature(&[&input, argument], unit),
            true,
        )?;
        let place = json!({"kind":{"Projection":[slot(1,&local),"Deref"]},"ty":self.vector});
        let operands = aggregate["Assign"][1]["Aggregate"][1]
            .as_array()
            .ok_or(FLOW)?;
        let init = operands
            .iter()
            .zip(fields)
            .map(|(v, (_, ty))| initializer(v, *ty, kind))
            .collect::<Result<Vec<_>>>()?;
        let row = slot(4, &self.element);
        let construct = json!({"Assign":[row,{"Aggregate":[{"Adt":[self.element["Untagged"]["Adt"],null,null]},operands]}]});
        if operands.len() != fields.len()
            || s != [
                &live(0),
                &live(3),
                &borrowed(slot(3, &receiver), place, "TwoPhaseMut", unit),
                &live(4),
                &live(5),
                &copied(
                    slot(5, argument),
                    slot(2, argument),
                    &witness(source, kind)?,
                ),
                &construct,
                &dead(5),
                *invoke,
                &dead(4),
                &dead(3),
                &dead(2),
                &dead(1),
                &json!("Return"),
            ]
        {
            return Err(FLOW.into());
        }
        let action = self.push_call(invoke, true, unit, slot(3, &receiver), row)?;
        Ok((kind, action, RowOp::Append(init)))
    }
}
