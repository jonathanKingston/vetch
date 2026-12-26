use super::*;

fn ty(unsigned: &str) -> Value {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":unsigned}}}})
}

fn use_operand(ty: &Value, operand: Value) -> Value {
    json!({"Structured":{
        "locals":{"arg_count":0,"locals":[{"index":0,"name":null,"ty":ty}]},
        "body":{"statements":[
            {"kind":{"StorageLive":0}},
            {"kind":{"Assign":[{"kind":{"Local":0},"ty":ty},{"Use":[operand,"Yes"]}]}},
            {"kind":"Return"}
        ]}
    }})
}

/// Pair an opaque core integer or a transparent local with its initializer.
fn source(width: &str, item: &str, local: Option<Value>) -> Value {
    let result = ty(if item == "BITS" { "U32" } else { width });
    let params = json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],
                        "outlives":[],"trait_type_constraints":[]});
    let path = if local.is_some() {
        json!([{"Ident":["limits",0]},{"Ident":[item,0]}])
    } else {
        json!([{"Ident":["core",0]},{"Ident":["num",0]},
            {"Impl":{"Ty":{"params":params,"skip_binder":ty(width),"kind":"InherentImplBlock"}}},
            {"Ident":[item,0]}])
    };
    let metadata = json!({"name":path,"is_local":local.is_some(),"is_extern":false,
        "opacity":if local.is_some() {"Transparent"} else {"Foreign"},
        "attr_info":{"public":true},"has_errors":false});
    let body = local.map_or(json!("Opaque"), |op| use_operand(&result, op));
    let decl = json!({"def_id":0,"item_meta":metadata,"generics":params,
        "src":{"GlobalInitializer":{"id":0,"generics":args()}},
        "signature":{"is_unsafe":false,"abi":"Rust","is_variadic":false,
                     "inputs":[],"output":result},"body":body});
    let unit = json!({"Untagged":{"Adt":{"id":0,"generics":args(),"builtin":"Tuple"}}});
    let global = json!({"def_id":0,"item_meta":metadata,"src":"Normal","global_kind":"NamedConst",
        "generics":params,"ty":result,"ptr_metadata":{"Untagged":{"kind":{"Adt":[null,[]]},"ty":unit}},
        "value":{"Untagged":{"ty":result,"kind":{"Call":[{"kind":{"Fun":0},"generics":args()},[]]}}}});
    json!({"preset":"Aeneas","crate_name":"limits","fun_decls":[decl],"global_decls":[global],
        "type_decls":[]})
}

fn with_context(raw: Value, check: impl FnOnce(&RecordContext<'_>, l::Place)) {
    with_profile(raw, c::PointerWidth::Bits32, check);
}

fn with_profile(
    raw: Value,
    profile: c::PointerWidth,
    check: impl FnOnce(&RecordContext<'_>, l::Place),
) {
    let paths = l::wire::Paths::collect(&raw);
    let mut source: l::Translated = serde_json::from_value(raw).unwrap();
    source.paths = paths;
    let global = source.global_decls[0].as_ref().unwrap();
    let place = json!({"kind":{"Global":{"id":0,"generics":args()}},"ty":global.ty});
    let records = RecordContext {
        shared_profile: Some(profile),
        word_source: Some(&source),
        promoted_globals: BTreeMap::from([(0, global)]),
        ..Default::default()
    };
    check(&records, serde_json::from_value(place).unwrap());
}

#[test]
fn usize_limits_require_a_matching_target_profile() {
    use c::PointerWidth::{Bits32, Bits64};
    for (profile, other, bytes, max) in [
        (Bits32, Bits64, 4, u64::from(u32::MAX)),
        (Bits64, Bits32, 8, u64::MAX),
    ] {
        for (name, ty, value) in [
            ("MIN", c::UInt::Usize, 0),
            ("MAX", c::UInt::Usize, max),
            ("BITS", c::UInt::U32, bytes * 8),
        ] {
            let mut raw = source("Usize", name, None);
            raw["target_information"] =
                json!([{"key":"test-target","value":{"target_pointer_size":bytes}}]);
            with_profile(raw.clone(), profile, |records, place| {
                assert_eq!(
                    read(records, &place).map(|c| c.value),
                    Ok(c::Value::UInt { ty, value })
                );
            });
            with_profile(raw, other, |records, place| {
                assert_eq!(read(records, &place).map(|c| c.value), Err(INVALID.into()));
            });
        }
    }
    with_context(source("Usize", "MAX", None), |records, place| {
        assert_eq!(read(records, &place).map(|c| c.value), Err(INVALID.into()));
    });
}

#[test]
fn opaque_integer_limits_are_exact_on_32_bit_targets() {
    for (width, kind, max, bits) in [
        ("U8", c::UInt::U8, u64::from(u8::MAX), 8),
        ("U32", c::UInt::U32, u64::from(u32::MAX), 32),
        ("U64", c::UInt::U64, u64::MAX, 64),
    ] {
        for (name, ty, value) in [
            ("MIN", kind, 0),
            ("MAX", kind, max),
            ("BITS", c::UInt::U32, bits),
        ] {
            with_context(source(width, name, None), |records, place| {
                assert_eq!(
                    read(records, &place).map(|c| c.value),
                    Ok(c::Value::UInt { ty, value })
                );
            });
        }
    }
}

#[test]
fn local_max_uses_its_own_body_and_cached_reads_recheck_types() {
    let op =
        json!({"Const":{"Untagged":{"ty":ty("U32"),"kind":{"Integer":{"Unsigned":["U32","17"]}}}}});
    with_context(source("U32", "MAX", Some(op)), |records, mut place| {
        assert_eq!(
            read(records, &place).map(|c| c.value),
            Ok(c::Value::UInt {
                ty: c::UInt::U32,
                value: 17
            })
        );
        place.ty = serde_json::from_value(ty("U8")).unwrap();
        assert_eq!(read(records, &place).map(|c| c.value), Err(INVALID.into()));
    });
}

#[test]
fn checked_arithmetic_is_preserved_and_overflow_refused() {
    let literal = |text: &str| json!({"Const":{"Untagged":{"ty":ty("U32"),"kind":{"Integer":{"Unsigned":["U32",text]}}}}});
    let product = |left: &str| {
        let mut raw = source("U32", "DOUBLE", Some(Value::Null));
        let body = &mut raw["fun_decls"][0]["body"]["Structured"]["body"];
        body["statements"][1]["kind"]["Assign"][1] =
            json!({"BinaryOp":[{"Mul":"Panic"},literal(left),literal("2")]});
        raw
    };
    with_context(product("10"), |records, place| {
        let constant = read(records, &place).unwrap();
        assert_eq!(
            constant.value,
            c::Value::UInt {
                ty: c::UInt::U32,
                value: 20
            }
        );
        assert!(
            constant
                .arithmetic
                .unwrap()
                .instructions
                .iter()
                .any(|i| matches!(
                    i.operation,
                    c::Operation::Binary {
                        op: c::Arithmetic::Mul,
                        ..
                    }
                ))
        );
    });
    with_context(product("4294967295"), |records, place| {
        assert!(matches!(read(records, &place),
            Err(reason) if reason.contains("scalar const item evaluation failed")));
    });
}

#[test]
fn cyclic_initializers_and_conflicting_index_entries_are_rejected() {
    let op = json!({"Read":{"kind":{"Global":{"id":0,"generics":args()}},"ty":ty("U32")}});
    with_context(source("U32", "MAX", Some(op)), |records, place| {
        assert_eq!(
            read(records, &place).map(|c| c.value),
            Err("cyclic scalar const item".into())
        );
    });
    let mut foreign = source("U64", "BITS", None);
    foreign["fun_decls"][0]["item_meta"]["name"][3] = json!({"Ident":["MIN",0]});
    with_context(foreign, |records, place| {
        assert_eq!(read(records, &place).map(|c| c.value), Err(INVALID.into()));
    });
}
