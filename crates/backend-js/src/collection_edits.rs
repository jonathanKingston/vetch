//! Standalone integer sort and mutable String operations. Only compiler-owned
//! syntax, validated export identifiers, local indices and quoted data reach Oxc.
use core_ir::collection_edits::{Action, Checked, Kind, Value};
use std::fmt::Write;

fn value(v: &Value) -> String {
    match v {
        Value::Local(i) => format!("v{i}"),
        Value::Flag(b) => b.to_string(),
        Value::Unit => "undefined".into(),
        Value::Text(s) => {
            let mut text = String::from("\"");
            for code in s.encode_utf16() {
                write!(text, "\\u{code:04x}").unwrap();
            }
            text.push('"');
            text
        }
    }
}

fn actions(code: &mut String, body: &[Action]) {
    for a in body {
        match a {
            Action::Bind(dest, v) => writeln!(code, "v{dest} = {};", value(v)).unwrap(),
            Action::Borrow(dest, owner) => writeln!(code, "v{dest} = {{value:v{owner}}};").unwrap(),
            Action::Clear(dest, cell) => {
                writeln!(code, "v{cell}.value = \"\"; v{dest} = undefined;").unwrap()
            }
            Action::Append(dest, cell, v) => writeln!(
                code,
                "v{cell}.value = v{cell}.value + {}; v{dest} = undefined;",
                value(v)
            )
            .unwrap(),
            Action::Sort(dest, slice) => writeln!(
                code,
                "v{dest} = void Array.prototype.sort.call(v{slice}, (a,b) => a - b);"
            )
            .unwrap(),
            Action::Branch(test, yes, no) => {
                writeln!(code, "if(v{test}) {{").unwrap();
                actions(code, yes);
                code.push_str("} else {\n");
                actions(code, no);
                code.push_str("}\n");
            }
            Action::Call {
                dest,
                function,
                args,
                write_back,
            } => {
                let args = args.iter().map(value).collect::<Vec<_>>().join(",");
                writeln!(code, "v{dest} = $f{function}({args});").unwrap();
                if let Some((cell, owner)) = write_back {
                    writeln!(code, "v{owner} = v{cell}.value;").unwrap();
                }
            }
        }
    }
}

fn guard(kind: Kind, i: usize) -> String {
    let name = match kind {
        Kind::Bool => return format!("$bool(v{i});"),
        Kind::Cell => {
            return format!(
                r#"if (v{i} === null || typeof v{i} !== "object" || !$text(v{i}.value)) throw new TypeError("Invalid string cell");"#
            );
        }
        Kind::String | Kind::Str => "$text",
        Kind::Vector { signed: true } => "$i32_list",
        Kind::Vector { signed: false } => "$u32_list",
        _ => unreachable!("checked input kind"),
    };
    format!(r#"if (!{name}(v{i})) throw new TypeError("Invalid Rust value");"#)
}

fn ts(kind: Kind) -> &'static str {
    match kind {
        Kind::Bool => "boolean",
        Kind::Str | Kind::String => "string",
        Kind::Cell => "{ value: string }",
        Kind::Unit => "void",
        Kind::Vector { .. } => "Array<number>",
        Kind::Slice { .. } => unreachable!("internal slice"),
    }
}

pub fn lower(unit: &Checked) -> Result<(String, String), String> {
    let mut code = String::new();
    let has = |k| {
        unit.functions()
            .values()
            .any(|f| f.locals[1..=f.arguments].contains(&k))
    };
    for (signed, name, test) in [
        (false, "$u32_list", "item >= 0 && item <= 4294967295"),
        (
            true,
            "$i32_list",
            "item >= -2147483648 && item <= 2147483647 && !Object.is(item, -0)",
        ),
    ] {
        if has(Kind::Vector { signed }) {
            writeln!(
                code,
                "function {name}(value) {{
                if (!Array.isArray(value)) return false;
                let i = 0;
                while (i < value.length) {{
                    const item = value[i];
                    if (!(Number.isInteger(item) && {test})) return false;
                    i = i + 1;
                }}
                return true;
            }}"
            )
            .unwrap();
        }
    }
    if has(Kind::Bool) {
        code.push_str(r#"function $bool(value) { if (typeof value !== "boolean") throw new TypeError("Expected a Rust bool"); }"#);
    }
    if has(Kind::Cell) || has(Kind::Str) || has(Kind::String) {
        code.push_str(r#"function $text(value) { return typeof value === "string" && value.isWellFormed(); }"#);
    }
    for (id, f) in unit.functions() {
        let args = (1..=f.arguments)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(code, "function $f{id}({args}) {{").unwrap();
        for (i, &kind) in f.locals.iter().enumerate().take(f.arguments + 1).skip(1) {
            code.push_str(&guard(kind, i));
        }
        let decls = std::iter::once(0)
            .chain(f.arguments + 1..f.locals.len())
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(code, "let {decls};").unwrap();
        actions(&mut code, &f.body);
        code.push_str("return v0; }\n");
    }
    let mut types = String::new();
    let mut exports = vec![];
    for (position, (id, name)) in unit.exports().iter().enumerate() {
        js_tooling::validate_export_name(name).map_err(|e| e.to_string())?;
        let f = &unit.functions()[id];
        let args = (1..=f.arguments)
            .map(|i| format!("v{i}: {}", ts(f.locals[i])))
            .collect::<Vec<_>>()
            .join(", ");
        let result = ts(f.locals[0]);
        if js_tooling::validate_binding_name(name).is_ok() {
            writeln!(types, "export function {name}({args}): {result};").unwrap();
        } else {
            // Like scalar declarations, export keywords through private bindings.
            let mut local = format!("$Export{position}");
            while unit.exports().iter().any(|(_, export)| export == &local) {
                local.push('$');
            }
            writeln!(types, "declare function {local}({args}): {result};").unwrap();
            writeln!(types, "export {{ {local} as {name} }};").unwrap();
        }
        exports.push(format!("$f{id} as {name}"));
    }
    writeln!(code, "export {{ {} }};", exports.join(", ")).unwrap();
    Ok((
        js_tooling::print_runtime_module(&code).map_err(|e| e.to_string())?,
        types,
    ))
}
