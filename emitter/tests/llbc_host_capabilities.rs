use llbc_emit_js::{llbc, llbc_host_capabilities::resolve};
use serde_json::{Value, json};
const SOURCE: &str = include_str!("fixtures/host-capabilities/actual-declarations.json");
const TABLE: &[u8] = include_bytes!("fixtures/host-capabilities/dom-bindings.json");
fn resolve_json(
    source: &Value,
    table: &Value,
) -> Result<Vec<llbc_emit_js::llbc_host_capabilities::ResolvedCapability>, String> {
    let source: llbc::Source = serde_json::from_value(source.clone()).map_err(|e| e.to_string())?;
    resolve(&source, &serde_json::to_vec(table).unwrap())
}
fn read_json_mut(s: &mut Value) -> &mut Value {
    s["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|slot| slot.get_mut("Ok"))
        .find(|f| f["body"]["Extern"]["symbol"] == "dom_read_json")
        .unwrap()
}
#[test]
fn actual_foreign_declarations_resolve_against_generated_capabilities_only() {
    let source: llbc::Source = serde_json::from_str(SOURCE).unwrap();
    let capabilities = resolve(&source, TABLE).unwrap();
    assert_eq!(capabilities.len(), 28);
    let read = capabilities
        .iter()
        .find(|c| c.symbol == "dom_read_json")
        .unwrap();
    assert_eq!(read.declaration, 138); // Artifact-local assertion, never a recognition rule.
    assert_eq!(read.target_module, "./dom-checked.mjs");
    assert_eq!(read.target_export, "dom_read_json");
    assert_eq!(read.readonly_regions, 1);
    assert_eq!(read.parameters[0].contract, "text");
    assert!(read.parameters[0].borrowed);
    assert_eq!(
        read.result.contract,
        "?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}"
    );
    assert!(!read.result.borrowed);
    assert!(
        read.result
            .nominal_types
            .is_superset(&[4, 25, 26, 24, 10].into_iter().collect())
    );
}
#[test]
fn forged_foreign_declarations_and_capability_mappings_refuse() {
    for mutation in 0..36 {
        let mut source: Value = serde_json::from_str(SOURCE).unwrap();
        let mut table: Value = serde_json::from_slice(TABLE).unwrap();
        match mutation {
            0 => read_json_mut(&mut source)["body"]["Extern"]["symbol"] = json!("not_authorized"),
            1 => read_json_mut(&mut source)["body"]["Extern"]["definition"] = json!("Linked"),
            2 => read_json_mut(&mut source)["src"] = json!("Builtin"),
            3 => read_json_mut(&mut source)["item_meta"]["is_local"] = json!(false),
            4 => read_json_mut(&mut source)["signature"]["is_unsafe"] = json!(true),
            5 => read_json_mut(&mut source)["signature"]["abi"] = json!("C"),
            6 => read_json_mut(&mut source)["signature"]["is_variadic"] = json!(true),
            7 => read_json_mut(&mut source)["signature"]["inputs"] = json!([]),
            8 => read_json_mut(&mut source)["generics"]["regions"][0]["late_bound"] = json!(false),
            9 => read_json_mut(&mut source)["generics"]["regions"] = json!([]),
            10 => read_json_mut(&mut source)["generics"]["types"] = json!([{"index":0}]),
            11 => {
                read_json_mut(&mut source)["signature"]["inputs"][0]["Untagged"]["Ref"][2] =
                    json!("Mut")
            }
            12 => {
                read_json_mut(&mut source)["signature"]["inputs"][0]["Untagged"]["Ref"][0] =
                    json!({"Var":{"Free":9}})
            }
            13 => {
                table["imports"]
                    .as_object_mut()
                    .unwrap()
                    .remove("dom_read_json");
            }
            14 => table["imports"]["dom_read_json"][1] = json!("wrong_export"),
            15 => table["host_signatures"]["dom_read_json"][1] = json!("text"),
            16 => {
                source["translated"]["type_decls"][25]["Ok"]["kind"]["Struct"][0]["ty"] =
                    json!({"Untagged":{"Scalar":"Bool"}})
            }
            17 => {
                source["translated"]["type_decls"][25]["Ok"]["kind"] =
                    json!({"Alias":{"Untagged":{"Scalar":"Bool"}}})
            }
            18 => {
                source["translated"]["type_decls"][4]["Ok"]["kind"]["Enum"][1]["fields"] = json!([])
            }
            19 => {
                let duplicate = read_json_mut(&mut source).clone();
                source["translated"]["fun_decls"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"Ok":duplicate}));
            }
            20 => {
                source["translated"]["type_decls"][25]["Ok"]["kind"]["Struct"][1]["name"] =
                    json!("version")
            }
            21 => {
                read_json_mut(&mut source)["signature"]["output"]["Untagged"]["Adt"]["generics"]["types"]
                    [0]["Untagged"]["Adt"]["id"] = json!(99999)
            }
            23 => {
                source["translated"]["type_decls"][4]["Ok"]["kind"]["Enum"][0]["discriminant"] =
                    json!({"Unsigned":["U32","0"]})
            }
            24 => source["translated"]["type_decls"][4]["Ok"]["src"] = json!("Builtin"),
            25 => {
                let mut duplicate = source["translated"]["type_decls"][4]["Ok"].clone();
                duplicate["def_id"] = json!(999);
                source["translated"]["type_decls"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"Ok":duplicate}));
            }
            26 => {
                source["translated"]["type_decls"][4]["Ok"]["kind"]["Enum"][1]["fields"][0]["is_positional"] =
                    json!(false)
            }
            27 => {
                read_json_mut(&mut source)["signature"]["output"]["Untagged"]["Adt"]["builtin"] =
                    json!("Tuple")
            }
            28 => source["translated"]["type_decls"][4]["Ok"]["generics"]["unknown"] = json!([]),
            29 => {
                source["translated"]["type_decls"][9]["Ok"]["item_meta"]["name"] =
                    json!({"Untagged":{"parent":null,"elem":{"Builtin":["Wrong",0]}}})
            }
            30 => source["has_errors"] = json!(true),
            31 => source["charon_version"] = json!("unknown"),
            32 => source["translated"]["preset"] = json!("unknown"),
            33 => source["translated"]["target_information"] = json!([]),
            34 => table["imports"]["dom_read_json"][0] = json!(""),
            35 => {
                source["translated"]["type_decls"][9]["Ok"]["kind"] =
                    json!({"Alias":{"Untagged":{"Scalar":"Bool"}}})
            }
            _ => {
                source["translated"]["type_decls"][26]["Ok"]["item_meta"]["is_local"] = json!(true)
            }
        }
        assert!(
            resolve_json(&source, &table).is_err(),
            "host mutation {mutation}"
        );
    }
}
#[test]
fn target_mapping_is_authority_input_not_source_text_or_core_semantics() {
    let source: Value = serde_json::from_str(SOURCE).unwrap();
    let mut table: Value = serde_json::from_slice(TABLE).unwrap();
    table["imports"]["dom_read_json"][0] = json!("./authorized-other-checked-boundary.mjs");
    let capabilities = resolve_json(&source, &table).unwrap();
    assert_eq!(
        capabilities
            .iter()
            .find(|c| c.symbol == "dom_read_json")
            .unwrap()
            .target_module,
        "./authorized-other-checked-boundary.mjs"
    );
}
