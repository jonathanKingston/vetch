//! Product results cannot be placed on the mutable ABI by copying back
//! their fields. Decode a success-state equation first, then match its
//! operands to the independently validated Rust operations.
use super::*;

const SHAPE: &str = "expected an exact single-field state pair";
const BODY_PAIR: &str = "expected a transfer with reset or two checked writes and a return";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PairDocument {
    live_aeneas_pair: Document,
}

pub(super) fn read(input: &[u8]) -> Result<Document> {
    let envelope: PairDocument = serde_json::from_slice(input).map_err(|_| SHAPE)?;
    let doc = envelope.live_aeneas_pair;
    if doc.version != 1
        || doc.functions.len() > 256
        || doc.records.len() != 2
        || doc
            .functions
            .iter()
            .filter(|f| !offset::companion(f))
            .count()
            != 1
    {
        return Err(SHAPE.into());
    }
    Ok(doc)
}

fn word(v: &Value) -> Result<u32> {
    let ("literal", [n]) = parts(v)? else {
        return Err(BODY_PAIR.into());
    };
    n.as_u64()
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(|| BODY_PAIR.into())
}

// A successful tuple reports the new field twice. Validate all
// siblings without turning their functional projections into JS reads.
fn store_reload(decl: &Declaration, receiver: &Record, result: c::Type) -> Result<Option<Update>> {
    let reference = c::Type::Record(c::RecordId(0));
    let body = &decl.body;
    let fields = &receiver.fields;
    if fields.is_empty()
        || !fields
            .iter()
            .all(|f| matches!(f.ty.core(), WORD | c::Type::Bool))
    {
        return Err(SHAPE.into());
    }
    let mut state: Vec<_> = (0..fields.len())
        .map(|i| json!(["field", 0, i, ["param", 0]]))
        .collect();
    match decl.parameters.as_slice() {
        [a, b] if a.core() == reference && b.core() == c::Type::Bool && result == c::Type::Bool => {
            let value = json!(["param", 1]);
            let index = body[1][2][1][2]
                .as_array()
                .and_then(|values| values.iter().position(|v| *v == value))
                .ok_or(BODY_PAIR)?;
            if fields
                .get(index)
                .is_none_or(|f| f.ty.core() != c::Type::Bool)
            {
                return Err(BODY_PAIR.into());
            }
            state[index] = value.clone();
            if *body != json!(["ret", ["record", 1, [value, ["record", 0, state]]]]) {
                return Err(BODY_PAIR.into());
            }
            Ok(Some(Update::BoolReload(index)))
        }
        [a] if a.core() == reference && result == WORD && body[3][0] == "ret" => {
            let index = body[2][1][2]
                .as_u64()
                .and_then(|i| usize::try_from(i).ok())
                .ok_or(BODY_PAIR)?;
            if fields.get(index).is_none_or(|f| f.ty.core() != WORD) {
                return Err(BODY_PAIR.into());
            }
            let delta = word(&body[2][2])?;
            state[index] = json!(["local", 0]);
            if *body
                != json!([
                    "bind",
                    "u32",
                    ["add", ["field", 0, index, ["param", 0]], ["literal", delta]],
                    ["ret", ["record", 1, [["local", 0], ["record", 0, state]]]]
                ])
            {
                return Err(BODY_PAIR.into());
            }
            Ok(Some(Update::CheckedReload(index, delta)))
        }
        _ => Ok(None),
    }
}

pub(super) fn schedule(decl: &Declaration, records: &[Record]) -> Result<(c::RecordId, Update)> {
    // The exporter interns the sole input record before the tuple.
    let [receiver, pair] = records else {
        return Err(SHAPE.into());
    };
    let [left, right] = pair.fields.as_slice() else {
        return Err(SHAPE.into());
    };
    let root = c::RecordId(0);
    let reference = c::Type::Record(root);
    if pair.name != "_product1"
        || left.name != "fst"
        || right.name != "snd"
        || right.ty.core() != reference
        || decl.result.core() != c::Type::Record(c::RecordId(1))
    {
        return Err(SHAPE.into());
    }
    if let Some(update) = store_reload(decl, receiver, left.ty.core())? {
        return Ok((root, update));
    }
    let [leaf] = receiver.fields.as_slice() else {
        return Err(SHAPE.into());
    };
    if leaf.ty.core() != WORD {
        return Err(SHAPE.into());
    }
    let body = &decl.body;
    let op = match decl.parameters.as_slice() {
        [a, b] if a.core() == reference && b.core() == reference && left.ty.core() == reference => {
            let reset = word(&body[1][2][1][2][0])?;
            if *body
                != json!([
                    "ret",
                    [
                        "record",
                        1,
                        [["param", 1], ["record", 0, [["literal", reset]]]]
                    ]
                ])
            {
                return Err(BODY_PAIR.into());
            }
            Update::Transfer(reset)
        }
        [a] if a.core() == reference && left.ty.core() == WORD => {
            let first = word(&body[2][2])?;
            let second = word(&body[3][2][2])?;
            let updated = json!(["record", 0, [["local", 1]]]);
            if *body
                != json!([
                    "bind",
                    "u32",
                    ["add", ["field", 0, 0, ["param", 0]], ["literal", first]],
                    [
                        "bind",
                        "u32",
                        ["add", ["local", 0], ["literal", second]],
                        ["ret", ["record", 1, [["local", 1], updated]]]
                    ]
                ])
            {
                return Err(BODY_PAIR.into());
            }
            Update::CheckedWrites(first, second)
        }
        _ => return Err(SHAPE.into()),
    };
    Ok((root, op))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn transfer() -> Value {
        json!({"live_aeneas_pair":{"version":1,
         "records":[{"name":"N.Cell","fields":[{"name":"n","ty":"u32"}]},
         {"name":"_product1","fields":[{"name":"fst","ty":{"record":0}},{"name":"snd","ty":{"record":0}}]}],
         "functions":[{"name":"N.save","parameters":[{"record":0},{"record":0}],"result":{"record":1},
          "body":["ret",["record",1,[["param",1],["record",0,[["literal",42]]]]]]}]}})
    }

    fn decode(v: &Value) -> Result<Update> {
        let doc = read(&serde_json::to_vec(v).unwrap())?;
        schedule(&doc.functions[0], &doc.records).map(|(_, u)| u)
    }

    #[test]
    fn nominal_pair_and_both_parameters_must_match() {
        let data = transfer();
        assert_eq!(decode(&data).unwrap(), Update::Transfer(42));
        assert!(decode(&json!({"private_aeneas_result":data["live_aeneas_pair"]})).is_err());
        for (path, value) in [
            ("/records/1/name", json!("N.Pair")),
            ("/records/1/fields/0/name", json!("snd")),
            ("/functions/0/parameters/1/record", json!(1)),
            ("/functions/0/body/1/2/0/1", json!(0)),
            ("/functions/0/body/1/2/1/2/0/1", json!(4294967296u64)),
        ] {
            let mut wrong = data.clone();
            *wrong["live_aeneas_pair"].pointer_mut(path).unwrap() = value;
            assert!(decode(&wrong).is_err(), "{path}");
        }
    }

    #[test]
    fn reloading_a_field_preserves_untouched_siblings() {
        let mut data = transfer();
        let doc = &mut data["live_aeneas_pair"];
        doc["records"][0]["fields"] =
            json!([{"name":"a","ty":"bool"},{"name":"b","ty":"u32"},{"name":"c","ty":"bool"}]);
        doc["records"][1]["fields"][0]["ty"] = json!("bool");
        let f = &mut doc["functions"][0];
        f["parameters"] = json!([{"record":0},"bool"]);
        f["body"] = json!([
            "ret",
            [
                "record",
                1,
                [
                    ["param", 1],
                    [
                        "record",
                        0,
                        [
                            ["field", 0, 0, ["param", 0]],
                            ["field", 0, 1, ["param", 0]],
                            ["param", 1]
                        ]
                    ]
                ]
            ]
        ]);
        assert_eq!(decode(&data).unwrap(), Update::BoolReload(2));
        for (i, v) in [
            (0, json!(["param", 1])),
            (1, json!(["literal", 0])),
            (2, json!(["field", 0, 2, ["param", 0]])),
        ] {
            let mut wrong = data.clone();
            wrong["live_aeneas_pair"]["functions"][0]["body"][1][2][1][2][i] = v;
            assert!(decode(&wrong).is_err());
        }
    }

    #[test]
    fn checked_reload_binds_selector_literal_and_result() {
        let mut data = transfer();
        let doc = &mut data["live_aeneas_pair"];
        doc["records"][0]["fields"] = json!([{"name":"a","ty":"u32"},{"name":"b","ty":"u32"}]);
        doc["records"][1]["fields"][0]["ty"] = json!("u32");
        let f = &mut doc["functions"][0];
        f["parameters"] = json!([{"record":0}]);
        f["body"] = json!([
            "bind",
            "u32",
            [
                "add",
                ["field", 0, 1, ["param", 0]],
                ["literal", 4294967295u32]
            ],
            [
                "ret",
                [
                    "record",
                    1,
                    [
                        ["local", 0],
                        ["record", 0, [["field", 0, 0, ["param", 0]], ["local", 0]]]
                    ]
                ]
            ]
        ]);
        assert_eq!(decode(&data).unwrap(), Update::CheckedReload(1, u32::MAX));
        for (p, v) in [
            ("/2/1/2", json!(0)),
            ("/2/1/2", json!(u64::MAX)),
            ("/2/2/1", json!(4294967296u64)),
            ("/3/1/2/0", json!(["local", 1])),
            ("/3/1/2/1/2/0", json!(["local", 0])),
        ] {
            let mut wrong = data.clone();
            *wrong["live_aeneas_pair"]["functions"][0]["body"]
                .pointer_mut(p)
                .unwrap() = v;
            assert!(decode(&wrong).is_err(), "{p}");
        }
    }

    #[test]
    fn both_updates_feed_the_current_local() {
        let mut data = transfer();
        let doc = &mut data["live_aeneas_pair"];
        doc["records"][1]["fields"][0]["ty"] = json!("u32");
        let f = &mut doc["functions"][0];
        f["parameters"] = json!([{"record":0}]);
        f["body"] = json!([
            "bind",
            "u32",
            ["add", ["field", 0, 0, ["param", 0]], ["literal", 4]],
            [
                "bind",
                "u32",
                ["add", ["local", 0], ["literal", 9]],
                [
                    "ret",
                    ["record", 1, [["local", 1], ["record", 0, [["local", 1]]]]]
                ]
            ]
        ]);
        assert_eq!(decode(&data).unwrap(), Update::CheckedWrites(4, 9));
        for (path, stale) in [("/3/2/1", 1), ("/3/3/1/2/0", 0), ("/3/3/1/2/1/2/0", 0)] {
            let mut wrong = data.clone();
            *wrong["live_aeneas_pair"]["functions"][0]["body"]
                .pointer_mut(path)
                .unwrap() = json!(["local", stale]);
            assert!(decode(&wrong).is_err(), "{path}");
        }
    }
}
