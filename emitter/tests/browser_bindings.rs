//! The ordinary browser generator and default compiler must agree before host review.
use serde_json::{Value, json};
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};

const DEFAULT: &[&str] = &[
    "sample.llbc",
    "sample.mjs",
    "bindings.json",
    "--export-arities",
    "arities.json",
];

struct Case(PathBuf);

impl Drop for Case {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl Case {
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("bindings-{name}-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        Self(dir)
    }

    fn bindgen(&self, args: &[&str]) {
        let status = Command::new(env!("CARGO_BIN_EXE_browser-host-bindgen"))
            .current_dir(&self.0)
            .arg("manifest.json")
            .args(args)
            .status()
            .unwrap();
        assert!(status.success());
    }

    fn generate(&self, bindings: Value) {
        let manifest = json!({
            "entry":"root", "core":"./sample.mjs", "exports":["root"], "bindings":bindings
        });
        fs::write(self.0.join("manifest.json"), manifest.to_string()).unwrap();
        self.bindgen(&["--bindings", "bindings.json", "host.mjs"]);
        let data = fs::read(self.0.join("bindings.json")).unwrap();
        let table: Value = serde_json::from_slice(&data).unwrap();
        assert_eq!(table["stable_host_imports"], true);
    }

    fn compile(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_llbc-emit-js"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }

    fn reject(&self, args: &[&str], message: &str) {
        let output = self.compile(args);
        assert_eq!(output.status.code(), Some(1));
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains(message), "{error}");
        for file in ["sample.mjs", "sample.d.mts", "arities.json"] {
            assert!(!self.0.join(file).exists(), "published {file}");
        }
    }
}

#[test]
fn generated_empty_imports_round_trip_through_the_default_compiler() {
    let case = Case::new("empty");
    case.generate(json!({}));

    // Use the first constant-return arm of the synthetic switch as a zero-argument entry.
    let mut source: Value =
        serde_json::from_str(include_str!("fixtures/switches/bool.llbc")).unwrap();
    let t = &mut source["translated"];
    t["crate_name"] = json!("synthetic");
    t["target_information"] = json!([{"key":"synthetic64","value":{"target_pointer_size":8}}]);
    let root = &mut t["fun_decls"][0]["Ok"];
    root["def_id"] = json!(0);
    root["signature"]["inputs"] = json!([]);
    let body = &mut root["body"]["Structured"];
    body["locals"]["arg_count"] = json!(0);
    body["locals"]["locals"].as_array_mut().unwrap().truncate(1);
    body["body"] = body["body"]["statements"][0]["kind"]["Switch"]["branches"][0].take();
    fs::write(case.0.join("sample.llbc"), source.to_string()).unwrap();

    let output = case.compile(DEFAULT);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(case.0.join("sample.mjs").is_file());
    assert!(case.0.join("sample.d.mts").is_file());
    case.bindgen(&["--check-exports", "arities.json"]);
}

#[test]
fn generated_imports_still_require_review_before_reading_llbc() {
    let case = Case::new("host");
    case.generate(json!({"read_flag":{"args":[],"result":"bool","op":{"read":{"literal":true}}}}));
    case.reject(DEFAULT, "no reviewed host authority for these bindings");
}

#[test]
fn shared_diagnostics_and_browser_bindings_stay_strict() {
    let case = Case::new("strict");
    let path = case.0.join("bindings.json");
    let shared = &["--shared", "sample.llbc", "sample.mjs", "bindings.json"];
    case.generate(json!({}));
    case.reject(shared, "unknown field `stable_host_imports`");
    fs::write(&path, r#"{"compact_local":true}"#).unwrap();
    case.reject(
        shared,
        concat!(
            "unknown field `compact_local`, expected one of `exports`, `imports`, `export_only`, ",
            "`owned_collections`, `checked_add_only`, `readable_locals`, `compact_locals`, ",
            "`scalar_core_root`, `host_signatures`, `callback_state` at line 1 column 16"
        ),
    );
    for (data, error) in [
        (r#"{"stable_host_imports":null}"#, "expected a boolean"),
        (r#"{"stable_host_imports":"true"}"#, "expected a boolean"),
        (
            r#"{"stable_host_imports":true,"stable_host_imports":false}"#,
            "duplicate field",
        ),
        (r#"{"stable_host_imports":true,"extra":1}"#, "unknown field"),
        (
            r#"{"stable_host_imports":true,"imports":{}}"#,
            "missing field `export_only`",
        ),
        (
            r#"{"stable_host_imports":true,"export_only":["root"]}"#,
            "missing field `imports`",
        ),
        (
            r#"{"stable_host_imports":true,"imports":{"x":["a","x"],"x":["b","x"]}}"#,
            "duplicate binding symbol",
        ),
    ] {
        fs::write(&path, data).unwrap();
        case.reject(DEFAULT, error);
    }
    let mut table: Value =
        serde_json::from_str(include_str!("../src/optional-text-host.json")).unwrap();
    table["owned_collections"] = json!(true);
    for stable in [true, false] {
        table["stable_host_imports"] = json!(stable);
        fs::write(&path, table.to_string()).unwrap();
        case.reject(DEFAULT, "unknown field `host_signatures`");
    }
}
