//! Lower Charon's fully monomorphized structured LLBC. The Aeneas preset
//! erases tuple declarations, so this opt-in representation is decoded before
//! the ordinary emitter's generic specialization pass. Follow declaration IDs
//! from one public entry. Unsupported reachable bodies are compilation errors.
mod builders;
mod byte_reads;
mod ops;
mod word_arrays;
use builders::mutable_scalar;
use serde::Deserialize;
use serde_json::Value as V;
use std::collections::BTreeSet;

type Result<T> = std::result::Result<T, String>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    monomorphic: Selection,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selection {
    entry: String,
    include: Vec<String>,
}

struct Module<'a> {
    t: &'a V,
    pending: BTreeSet<usize>,
    done: BTreeSet<usize>,
    constants: BTreeSet<usize>,
    share_words: bool,
    indices: word_arrays::Indices,
    include: Vec<String>,
}

fn list(x: &V) -> Result<&[V]> {
    x.as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "expected LLBC list".into())
}

fn id(x: &V) -> Result<usize> {
    x.as_u64()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or_else(|| "expected numeric LLBC id".into())
}

fn tag(x: &V) -> Result<(&str, &V)> {
    if let Some(s) = x.as_str() {
        return Ok((s, x));
    }
    let map = x
        .as_object()
        .filter(|m| m.len() == 1)
        .ok_or("expected LLBC variant")?;
    let (key, value) = map.iter().next().ok_or("empty variant")?;
    Ok((key, value))
}

fn path(d: &V) -> Result<String> {
    Ok(list(&d["item_meta"]["name"])?
        .iter()
        .filter_map(|p| p["Ident"][0].as_str())
        .collect::<Vec<_>>()
        .join("::"))
}

fn scalar(ty: &V) -> &str {
    ty["Untagged"]["Scalar"]["Integer"]["Unsigned"]
        .as_str()
        .unwrap_or("")
}

fn size(x: &V) -> Result<usize> {
    let n = &x["Untagged"]["kind"]["Integer"]["Unsigned"];
    if n[0] != "Usize" {
        return Err("expected a usize length".into());
    }
    n[1].as_str()
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| "invalid array size".into())
}

fn bytes(ty: &V) -> bool {
    scalar(&ty["Untagged"]["Slice"][0]) == "U8"
}

fn literal(x: &V) -> Result<String> {
    let (key, value) = tag(&x["Untagged"]["kind"])?;
    match key {
        "Bool" if value.is_boolean() => Ok(value.to_string()),
        "Integer" => {
            let (_, pair) = tag(value)?;
            let n = pair[1]
                .as_str()
                .and_then(|s| s.parse::<u64>().ok())
                .ok_or("invalid integer")?;
            match pair[0].as_str() {
                Some("U64") => Ok(format!("{n}n")),
                Some("U8" | "U32" | "Usize" | "I32") if n <= u32::MAX as u64 => Ok(n.to_string()),
                _ => Err("unsupported integer literal".into()),
            }
        }
        "Discriminant" => Ok(id(&value[1])?.to_string()),
        "Str" if value.is_string() => Ok(value.to_string()),
        _ => Err(format!("unsupported constant {key}")),
    }
}

// The monomorphic preset requires an explicit error flag and keeps tuples.
// Share the indexed declaration decoder without running specialization.
#[derive(Deserialize)]
struct Input {
    charon_version: String,
    has_errors: bool,
    #[serde(deserialize_with = "crate::llbc::wire::tables")]
    translated: V,
}

pub fn emit(input: &[u8], config: &[u8]) -> Result<(String, String)> {
    let Config {
        monomorphic: Selection { entry, include },
    } = serde_json::from_slice(config).map_err(|e| format!("monomorphic bindings: {e}"))?;
    let source: Input = serde_json::from_slice(input).map_err(|e| format!("LLBC JSON: {e}"))?;
    let t = &source.translated;
    if source.charon_version != "0.1.343"
        || source.has_errors
        || !t["preset"].is_null()
        || t["runtime_checks"]["overflow_checks"] != true
        || list(&t["target_information"])?.len() != 1
        || t["target_information"][0]["value"]["target_pointer_size"] != 8
    {
        return Err("expected checked 64-bit Charon 0.1.343 monomorphic LLBC".into());
    }
    let roots: Vec<_> = list(&t["fun_decls"])?
        .iter()
        .filter(|f| f["item_meta"]["is_local"] == true && path(f).is_ok_and(|p| p == entry))
        .collect();
    let [root] = roots.as_slice() else {
        return Err(format!("expected one local entry {entry}"));
    };
    let sig = &root["signature"];
    let arg = &sig["inputs"][0]["Untagged"]["Ref"];
    let out = &sig["output"]["Untagged"]["Array"];
    if root["item_meta"]["attr_info"]["public"] != true
        || sig["is_unsafe"] != false
        || sig["abi"] != "Rust"
        || list(&sig["inputs"])?.len() != 1
        || arg[2] != "Shared"
        || !bytes(&arg[1])
        || scalar(&out[0]) != "U8"
    {
        return Err("expected safe public fn(&[u8]) -> [u8; N]".into());
    }
    let n = size(&out[1])?;
    let name = entry.rsplit("::").next().ok_or("missing entry name")?;
    if name.is_empty()
        || name == "then"
        || name.starts_with(|c: char| c.is_ascii_digit())
        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err("invalid export".into());
    }
    let start = id(&root["def_id"])?;
    let mut m = Module {
        t,
        pending: BTreeSet::from([start]),
        done: BTreeSet::new(),
        constants: BTreeSet::new(),
        share_words: false,
        indices: Default::default(),
        include,
    };
    let mut js = String::from("// Generated by Vetch from monomorphized Charon LLBC.\n");
    js.push_str(include_str!("runtime.js"));
    while let Some(i) = m.pending.pop_first() {
        if m.done.insert(i) {
            let d = &t["fun_decls"][i];
            let code = m
                .function(d, i)
                .map_err(|e| format!("{}: {e}", path(d).unwrap_or_default()))?;
            js.push_str(&code);
        }
    }
    for i in m.constants {
        js.push_str(&format!("let $c{i};\n"));
    }
    js.push_str(&format!(
        r#"
function $entry(message) {{
  if (!(message instanceof Uint8Array)) throw new TypeError("Expected Uint8Array");
  const output = $f{start}(new Uint8Array(message.buffer, message.byteOffset, message.length));
  if (output.length !== {n}) throw new Error("Invalid result length");
  return Uint8Array.from(output);
}}
export {{ $entry as {name} }};
"#
    ));
    js_tooling::validate_binding_name(name).map_err(|e| e.to_string())?;
    Ok((
        js_tooling::print_runtime_module(&js).map_err(|e| format!("monomorphic module: {e:?}"))?,
        format!("export function {name}(message: Uint8Array): Uint8Array;\n"),
    ))
}

impl Module<'_> {
    fn function(&mut self, d: &V, i: usize) -> Result<String> {
        let body = &d["body"]["Structured"];
        if body.is_null() || id(&d["def_id"])? != i {
            return Err("missing structured LLBC body".into());
        }
        let argc = id(&body["locals"]["arg_count"])?;
        let count = list(&body["locals"]["locals"])?.len();
        if argc >= count || argc != list(&d["signature"]["inputs"])?.len() {
            return Err("invalid locals".into());
        }
        let args = (1..=argc)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let locals = std::iter::once(0)
            .chain(argc + 1..count)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let label = path(d)?;
        if label.contains(['\r', '\n', '\u{2028}', '\u{2029}']) {
            return Err("invalid monomorphic declaration path".into());
        }
        let mut js = format!("\n// {label}\nfunction $f{i}({args}) {{\n  let {locals};\n");
        self.indices = Default::default();
        self.share_words = word_arrays::read_only_words(self.t, d);
        self.block(&body["body"], &mut js, "  ", 0)?;
        js.push_str("}\n");
        Ok(js)
    }

    fn block(&mut self, b: &V, js: &mut String, indent: &str, depth: usize) -> Result<()> {
        let mut stmts = list(&b["statements"])?;
        while let Some((stmt, rest)) = stmts.split_first() {
            if let Some((src, dst)) = self.be_read(stmts) {
                // Require the ordinary emitter to accept all three calls too.
                for i in [0, 2, 4] {
                    self.call(&stmts[i]["kind"]["Call"]["call"])?;
                }
                js.push_str(&format!("{indent}v{dst} = $readBE(v{src});\n"));
                stmts = &stmts[6..];
                continue;
            }
            stmts = rest;
            let (key, x) = tag(&stmt["kind"])?;
            let line = match key {
                "StorageLive" | "StorageDead" => {
                    self.indices.forget(x);
                    continue;
                }
                "Borrowck" if x.get("FakeRead").is_some() => continue,
                "Return" => "return v0".to_owned(),
                "Assign" => {
                    let value = self.rvalue(&x[1], &x[0]["ty"])?;
                    self.assign(&x[0], value)?
                }
                "Call" => {
                    let value = self.call(&x["call"])?;
                    self.assign(&x["dest"], value)?
                }
                "Assert" if x["on_failure"] == "Panic" => {
                    let expected = x["assert"]["expected"]
                        .as_bool()
                        .ok_or("invalid assertion")?;
                    format!(
                        "if ({} !== {expected}) $panic()",
                        self.operand(&x["assert"]["cond"])?
                    )
                }
                "Switch" => {
                    let data = &x["data"];
                    let test = match tag(&data["scrutinee"])? {
                        ("Value", op) => self.operand(op)?,
                        ("Discriminant", p) => format!("{}.tag", self.place(p)?),
                        _ => return Err("unsupported scrutinee".into()),
                    };
                    let cases = list(&x["branches"])?;
                    for pair in list(&data["branches"])? {
                        let value = literal(&pair[0])?;
                        let case = cases.get(id(&pair[1])?).ok_or("missing branch")?;
                        js.push_str(&format!("{indent}if ({test} === {value}) {{\n"));
                        self.block(case, js, &format!("{indent}  "), depth)?;
                        js.push_str(&format!("{indent}}} else {{\n"));
                    }
                    if data["fallback"].is_null() {
                        js.push_str(&format!("{indent}  $panic();\n"));
                    } else {
                        self.block(
                            cases
                                .get(id(&data["fallback"])?)
                                .ok_or("missing fallback")?,
                            js,
                            &format!("{indent}  "),
                            depth,
                        )?;
                    }
                    for _ in list(&data["branches"])? {
                        js.push_str(&format!("{indent}}}\n"));
                    }
                    continue;
                }
                "Loop" => {
                    if let Some(zip) = self.zip_be_loop(x) {
                        js.push_str(&format!("{indent}$drainBE(v{zip});\n"));
                    }
                    // Preserve normal validation and emit the fallback even
                    // for a match. It also performs the final exhaustion step.
                    js.push_str(&format!("{indent}while (true) {{\n"));
                    self.block(x, js, &format!("{indent}  "), depth + 1)?;
                    js.push_str(&format!("{indent}}}\n"));
                    continue;
                }
                "Continue" | "Break" if *x == 0 && depth > 0 => key.to_ascii_lowercase(),
                _ => return Err(format!("unsupported statement {key}")),
            };
            if self.share_words {
                self.indices.update(key, x);
            }
            js.push_str(&format!("{indent}{line};\n"));
        }
        Ok(())
    }

    fn assign(&mut self, p: &V, rhs: String) -> Result<String> {
        if p["kind"]["Projection"][1] == "Deref"
            && !mutable_scalar(&p["kind"]["Projection"][0]["ty"])
        {
            if p["ty"]["Untagged"].get("Array").is_some() {
                return Ok(format!("$overwrite({}, {rhs})", self.place(p)?));
            }
            return Err("unsupported write through a reference".into());
        }
        Ok(format!("{} = {rhs}", self.place(p)?))
    }

    fn place(&mut self, p: &V) -> Result<String> {
        match tag(&p["kind"])? {
            ("Global", g) => self.global(id(&g["id"])?),
            ("Local", i) => Ok(format!("v{}", id(i)?)),
            ("Projection", proj) => {
                let base = self.place(&proj[0])?;
                match tag(&proj[1])? {
                    ("Deref", _) if mutable_scalar(&proj[0]["ty"]) => Ok(format!("{base}.value")),
                    ("Deref", _) => Ok(base),
                    ("PtrMetadata", _) => Ok(format!("{base}.length")),
                    ("Field", field) => Ok(format!("{base}[{}]", id(&field[1])?)),
                    ("Index", index) if index["from_end"] == false => {
                        let offset = &index["offset"];
                        if let Some(n) = self.indices.resolve(&proj[0]["ty"], offset) {
                            return Ok(format!("{base}[{n}]"));
                        }
                        Ok(format!("{base}[$index({base}, {})]", self.operand(offset)?))
                    }
                    (k, _) => Err(format!("unsupported projection {k}")),
                }
            }
            (k, _) => Err(format!("unsupported place {k}")),
        }
    }

    fn operand(&mut self, op: &V) -> Result<String> {
        match tag(op)? {
            ("Const", c) => literal(c),
            ("Read" | "Move", p) => self.place(p),
            ("Copy", pair) => {
                let p = &pair[0];
                let code = self.place(p)?;
                if self.share_words
                    && word_arrays::shareable(&p["ty"])
                    && word_arrays::local_source(p)
                {
                    return Ok(code);
                }
                if !p["ty"]["Untagged"]["Array"].is_null() || self.generic_size(&p["ty"]).is_ok() {
                    return Ok(format!("{code}.slice()"));
                }
                match tag(&p["ty"]["Untagged"])? {
                    ("Scalar" | "RawPtr" | "Ref", _) => Ok(code),
                    _ => Err("unsupported aggregate copy".into()),
                }
            }
            (k, _) => Err(format!("unsupported operand {k}")),
        }
    }

    fn operands(&mut self, ops: &V) -> Result<Vec<String>> {
        list(ops)?.iter().map(|x| self.operand(x)).collect()
    }

    fn rvalue(&mut self, r: &V, ty: &V) -> Result<String> {
        match tag(r)? {
            ("Use", x) => self.operand(&x[0]),
            ("Ref" | "RawPtr", x) => self.borrow(x),
            ("UnaryOp", x) => self.cast(x, ty),
            ("BinaryOp", x) => self.binary(x, ty),
            ("Aggregate", x) => {
                let fields = self.operands(&x[1])?.join(", ");
                match tag(&x[0])? {
                    ("Array", _) if scalar(&ty["Untagged"]["Array"][0]) == "U8" => {
                        Ok(format!("Uint8Array.of({fields})"))
                    }
                    ("Array", _) => Ok(format!("[{fields}]")),
                    ("Adt", a) if a[2].is_null() => {
                        if a[1].is_null() {
                            Ok(format!("[{fields}]"))
                        } else {
                            Ok(format!(
                                "Object.assign([{fields}], {{tag: {}}})",
                                id(&a[1])?
                            ))
                        }
                    }
                    _ => Err("unsupported aggregate".into()),
                }
            }
            ("Repeat", x) if x["operand"].get("Const").is_some() => {
                let ctor = match scalar(&ty["Untagged"]["Array"][0]) {
                    "U8" => "new Uint8Array",
                    "U32" => "Array",
                    _ => return Err("unsupported array repeat".into()),
                };
                Ok(format!(
                    "{ctor}({}).fill({})",
                    size(&x["count"])?,
                    self.operand(&x["operand"])?
                ))
            }
            (k, _) => Err(format!("unsupported rvalue {k}")),
        }
    }

    fn emits_body(&self, d: &V, name: &str) -> bool {
        d["item_meta"]["is_local"] == true
            || self
                .include
                .iter()
                .any(|dep| name.starts_with(&format!("{dep}::")))
    }

    fn call(&mut self, call: &V) -> Result<String> {
        let i = id(&call["func"]["Regular"]["kind"]["Fun"])
            .map_err(|_| "expected direct monomorphic call")?;
        let d = &self.t["fun_decls"][i];
        let args = self.operands(&call["args"])?;
        if id(&d["def_id"])? != i || list(&d["signature"]["inputs"])?.len() != args.len() {
            return Err("invalid callee or arity".into());
        }
        let name = path(d)?;
        if self.emits_body(d, &name) {
            self.pending.insert(i);
            return Ok(format!("$f{i}({})", args.join(", ")));
        }
        self.core_call(&name, &d["signature"], &args)
    }
}
