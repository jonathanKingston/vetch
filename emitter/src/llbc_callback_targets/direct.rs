//! A small independent source fixture for ordinary cargo test. Numeric IDs
//! intentionally differ from declaration positions. No runtime is involved.
use super::*;

fn direct() -> (l::Source, Vec<u8>) {
    let arguments = json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]});
    let state = json!({"Untagged":{"Adt":{"id":10,"generics":arguments,"builtin":null}}});
    let unit = json!({"Untagged":{"Adt":{"id":11,"generics":arguments,"builtin":"Tuple"}}});
    let free = json!({"Var":{"Free":0}});
    let bound = json!({"Var":{"Bound":[0,0]}});
    let region = json!({"Body":0});
    let binder = |late| json!({"index":0,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":late});
    let params = |regions: Value| json!({"regions":regions,"types":[],"const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]});
    let receiver = |r: &Value| json!({"Untagged":{"Ref":[r,state,"Mut"]}});
    let signature = |inputs: Value, output: &Value| {
        json!({
            "is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":inputs,"output":output
        })
    };
    let bind = |skip: Value| json!({"regions":[binder(false)],"outlives":[],"skip_binder":skip});
    let item = |r: &Value| {
        json!({"kind":{"Fun":88},"generics":{
            "regions":[r],"types":[],"const_generics":[],"trait_refs":[]
        }})
    };
    let pointer = json!({"Untagged":{"FnPtr":bind(signature(json!([receiver(&bound)]),&unit))}});
    let constant = json!({"Const":{"Untagged":{
        "kind":{"FnDef":item(&region)},"ty":{"Untagged":{"FnDef":bind(item(&bound))}}
    }}});
    let place = |id, ty: &Value| json!({"kind":{"Local":id},"ty":ty});
    let local =
        |id, ty: &Value| json!({"index":id,"ty":ty,"borrowck_constraints":[],"drop_flag_for":null});
    let make = |ty: &Value| json!({"Assign":[place(0,ty),{"Aggregate":[{"Adt":[ty["Untagged"]["Adt"],null,null]},[]]}]});
    let register = json!({"Call":{
        "call":{"func":{"Regular":{"kind":{"Fun":32},"generics":arguments}},
                "args":[{"Move":place(1,&pointer)}],"safety":"Inherit"},
        "dest":place(2,&unit),"on_unwind":{"statements":[{"kind":"UnwindResume"}]}
    }});
    let constructor = json!({"Structured":{"bound_body_regions":1,
    "locals":{"arg_count":0,"locals":[local(0,&state),local(1,&pointer),local(2,&unit)]},
    "body":{"statements":[
        {"kind":{"StorageLive":0}},{"kind":{"StorageLive":2}},{"kind":{"StorageLive":1}},
        {"kind":{"Assign":[place(1,&pointer),{"UnaryOp":[{"Cast":"FnDefToFnPtr"},constant]}]}},
        {"kind":register},{"kind":{"StorageDead":1}},{"kind":{"StorageDead":2}},
        {"kind":make(&state)},{"kind":"Return"}
    ]}}});
    let handler = json!({"Structured":{"bound_body_regions":1,
        "locals":{"arg_count":1,"locals":[local(0,&unit),local(1,&receiver(&region))]},
        "body":{"statements":[{"kind":{"StorageLive":0}},{"kind":make(&unit)},
                              {"kind":{"StorageDead":1}},{"kind":"Return"}]}}});
    let meta = |name: &str, external: bool| {
        json!({
            "name":{"Untagged":{"parent":{"Untagged":{"parent":null,"elem":{"Ident":["example",0]}}},"elem":{"Ident":[name,0]}}},"is_local":true,
            "is_extern":external,"attr_info":{"public":name=="start"},"opacity":"Transparent"
        })
    };
    let mut source = json!({"charon_version":"0.1.343","has_errors":false,"translated":{
        "preset":"Aeneas","crate_name":"example","global_decls":[],
        "target_information":[{"key":"test","value":{"target_pointer_size":8}}],
        "type_decls":[
            {"def_id":10,"item_meta":meta("State",false),"kind":{"Struct":[]},"src":"Normal","generics":params(json!([]))},
            {"def_id":11,"item_meta":{"name":{"Untagged":{"parent":null,"elem":{"Builtin":[{"Tuple":0},0]}}},"is_local":false,"is_extern":false,"attr_info":{"public":false}},"kind":"Opaque","src":{"Builtin":"Tuple"}}
        ],
        "fun_decls":[
            {"def_id":88,"item_meta":meta("tick",false),"src":"Normal","generics":params(json!([binder(true)])),
             "signature":signature(json!([receiver(&free)]),&unit),"body":handler},
            {"def_id":32,"item_meta":meta("register",true),"src":"Normal","generics":params(json!([])),
             "signature":signature(json!([pointer]),&unit),"body":{"Extern":{"symbol":"register","definition":"Unlinked"}}},
            {"def_id":7,"item_meta":meta("start",false),"src":"Normal","generics":params(json!([])),
             "signature":signature(json!([]),&state),"body":constructor}
        ]
    }});
    for table in ["fun_decls", "type_decls"] {
        for entry in source["translated"][table].as_array_mut().unwrap() {
            *entry = json!({"Ok":entry.take()});
        }
    }
    let table = json!({"callback_state":"start","imports":{"register":["./host.mjs","register"]},
        "host_signatures":{"register":[["fn(&mut state)"],"unit"]}});
    (
        serde_json::from_value(source).unwrap(),
        serde_json::to_vec(&table).unwrap(),
    )
}

#[test]
fn resolves_direct_named_cast_by_declaration_id() {
    let (source, table) = direct();
    let checked = resolve(&source, &table).unwrap();
    assert_eq!((checked.state_export, checked.state_type), (7, 10));
    assert_eq!(
        checked.sites,
        [Site {
            target: 88,
            host: 32,
            transfers: vec![Transfer {
                caller: 7,
                assignment: 3,
                input: None,
                temporary: 1,
                callee: 32,
                argument: 0,
                destination: 2
            }]
        }]
    );
}

#[test]
fn contract_alone_cannot_admit_an_unbound_or_unused_item() {
    let (mut source, table) = direct();
    for (path, change) in [
        (
            "/3/kind/Assign/1/UnaryOp/1/Const/Untagged/kind/FnDef/kind/Fun",
            json!(32),
        ),
        (
            "/3/kind/Assign/1/UnaryOp/1/Const/Untagged/ty/Untagged/FnDef/outlives",
            json!([null]),
        ),
        ("/4/kind/Call/call/args/0/Move/kind/Local", json!(2)),
        ("/5/kind", json!({"StorageDead":2})),
    ] {
        let replace = |s: &mut l::Source, v| {
            let root = s.translated.fun_decls[2].as_mut().unwrap();
            std::mem::replace(
                root.body["Structured"]["body"]["statements"]
                    .pointer_mut(path)
                    .unwrap(),
                v,
            )
        };
        let old = replace(&mut source, change);
        llbc_host_capabilities::resolve(&source, &table).unwrap();
        assert!(resolve(&source, &table).is_err(), "accepted {path}");
        replace(&mut source, old);
    }
}
