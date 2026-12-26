//! Emit only closed, checked procedure graphs. Slot and declaration indices
//! are integers. The only user-visible names are validated module exports.
use core_ir::procedures::*;
use std::fmt::Write;

fn place(p: &Place) -> String {
    match p {
        Place::Local(i) => format!("v[{i}]"),
        Place::Deref(x) => format!("{}.value", place(x)),
        Place::Field(x, _, i) => format!("{}.fields[{i}]", place(x)),
    }
}

fn borrow(p: &Place) -> String {
    match p {
        Place::Local(i) => format!("new $Ref(v, {i})"),
        Place::Deref(x) => place(x),
        Place::Field(x, _, i) => format!("new $Ref({}.fields, {i})", place(x)),
    }
}

fn literal(l: Literal) -> String {
    match l {
        Literal::Bool(b) => b.to_string(),
        Literal::Integer(Scalar::U64 | Scalar::Usize, n) => format!("{n}n"),
        Literal::Integer(_, n) => n.to_string(),
        Literal::FloatBits(bits) => {
            let x = f64::from_bits(bits);
            if x.is_nan() {
                "NaN".into()
            } else if x.is_infinite() {
                if x.is_sign_negative() {
                    "-Infinity".into()
                } else {
                    "Infinity".into()
                }
            } else {
                x.to_string()
            }
        }
    }
}

fn value(v: &Operand) -> String {
    match v {
        Operand::Literal(l) => literal(*l),
        Operand::Load(p) => place(p),
        Operand::Copy(p) => format!("$copy({})", place(p)),
        Operand::Constant(id) => format!("$copy($constants[{id}] ??= $f{id}())"),
    }
}

fn binary(ty: Scalar, op: Binary, mode: Overflow, a: &Operand, b: &Operand) -> String {
    use Binary::*;
    let (x, y) = (value(a), value(b));
    let token = match op {
        Eq => "===",
        Ne => "!==",
        Lt => "<",
        Le => "<=",
        Gt => ">",
        Ge => ">=",
        And => "&",
        Or => "|",
        Xor => "^",
        Shl => "<<",
        Shr if ty == Scalar::U32 => ">>>",
        Shr => ">>",
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        Rem => "%",
    };
    match op {
        Shl | Shr => {
            format!("$shift(\"{ty:?}\", {}, {x}, {y})", op == Shr)
        }
        And | Or | Xor if ty == Scalar::U32 => format!("({x} {token} {y}) >>> 0"),
        And | Or | Xor if ty == Scalar::Bool => format!("!!({x} {token} {y})"),
        Add | Sub | Mul | Div | Rem if ty != Scalar::F64 => {
            format!("$int(\"{ty:?}\", \"{op:?}\", \"{mode:?}\", {x}, {y})")
        }
        _ => format!("({x} {token} {y})"),
    }
}

fn builtin(op: Builtin, args: &[String]) -> String {
    use Builtin::*;
    let a = &args[0];
    match op {
        UnwrapOption => format!("$unwrap({a}, 1)"),
        UnwrapResult => format!("$unwrap({a}, 0)"),
        ResultDefault => format!("$default({a}, 0, {})", args[1]),
        OptionDefault => format!("$default({a}, 1, {})", args[1]),
        Apply(kind, id) => {
            let default = if kind == Combinator::MapOr {
                args[1].as_str()
            } else {
                "undefined"
            };
            format!(
                "$apply(\"{kind:?}\", $f{id}, {a}, {default}, {})",
                args.last().expect("closure receiver")
            )
        }
        BranchResult => format!("$branch({a})"),
        Residual | Identity => a.clone(),
        RangeInclusive => format!("{{ fields: [{a}, {}], inclusive: true }}", args[1]),
        Reverse => format!("$reverse({a})"),
        Enumerate => format!("$enumerate({a})"),
        Next => format!("$next({a}.value)"),
        Items => format!("$items({a})"),
        Chunks => format!("$chunks({a}, {})", args[1]),
        Zip => format!("$zip({a}, {})", args[1]),
        Index => format!("$index({a}, {})", args[1]),
        Repeat(n) => format!("new Array({n}).fill({a})"),
        IntoArray(n) => format!("$intoArray({a}, {n})"),
        RotateRight => format!("$rotate({a}, {})", args[1]),
        FromBigEndian => format!("$bigEndian({a})"),
    }
}

fn expression(e: &Expression) -> String {
    let list = |vs: &[Operand]| vs.iter().map(value).collect::<Vec<_>>().join(", ");
    match e {
        Expression::Use(v) => value(v),
        Expression::Borrow { source, .. } => borrow(source),
        Expression::Binary(t, op, mode, x, y) => binary(*t, *op, *mode, x, y),
        Expression::Cast(from, to, x) => format!("$cast(\"{from:?}\", \"{to:?}\", {})", value(x)),
        Expression::Neg(Scalar::F64, x) => format!("-({})", value(x)),
        Expression::Neg(_, x) => format!("$neg({})", value(x)),
        Expression::Not(Scalar::Bool, x) => format!("!({})", value(x)),
        Expression::Not(Scalar::U32, x) => format!("~({}) >>> 0", value(x)),
        Expression::Not(_, x) => format!("~({})", value(x)),
        Expression::Product(tag, fields) => {
            format!("{{ tag:{}, fields:[{}] }}", tag.unwrap_or(0), list(fields))
        }
        Expression::Array(fields) => format!("[{}]", list(fields)),
        Expression::Call(id, args) => format!("$f{id}({})", list(args)),
        Expression::Builtin(op, args) => builtin(*op, &args.iter().map(value).collect::<Vec<_>>()),
    }
}

fn statements(code: &mut String, steps: &[Step], depth: usize) {
    for step in steps {
        match step {
            // Initialisation was checked in Core. Do not retain dead values.
            Step::Clear(i) => writeln!(code, "v[{i}] = undefined;").unwrap(),
            Step::Set(p, e) => writeln!(code, "{} = {};", place(p), expression(e)).unwrap(),
            Step::Switch {
                test,
                discriminant,
                cases,
                fallback,
                arms,
            } => {
                let tag = if *discriminant { ".tag" } else { "" };
                writeln!(code, "switch ({}{tag}) {{", value(test)).unwrap();
                for (i, arm) in arms.iter().enumerate() {
                    let mut live = false;
                    for (v, index) in cases {
                        if *index == i {
                            writeln!(code, "case {}:", literal(*v)).unwrap();
                            live = true;
                        }
                    }
                    if *fallback == Some(i) {
                        code.push_str("default:\n");
                        live = true;
                    }
                    if live {
                        statements(code, arm, depth);
                        code.push_str("break;\n");
                    }
                }
                if fallback.is_none() {
                    code.push_str("default: $panic();\n");
                }
                code.push_str("}\n");
            }
            Step::Loop(b) => {
                writeln!(code, "$loop{depth}: while (true) {{").unwrap();
                statements(code, b, depth + 1);
                code.push_str("}\n");
            }
            Step::Break(n) => writeln!(code, "break $loop{};", depth - 1 - n).unwrap(),
            Step::Continue(n) => writeln!(code, "continue $loop{};", depth - 1 - n).unwrap(),
            Step::Return => code.push_str("return v[0];\n"),
        }
    }
}

fn scalar_type(t: Scalar) -> &'static str {
    match t {
        Scalar::Bool => "boolean",
        Scalar::U64 => "bigint",
        _ => "number",
    }
}
fn ts(t: &Input) -> &'static str {
    match t {
        Input::Scalar(t) => scalar_type(*t),
        Input::Fixed { byte: true, .. } => "Array<number> | Uint8Array",
        Input::Fixed { byte: false, .. } => "Array<number> | Uint32Array",
        Input::Blocks { .. } => "Array<Array<number> | Uint8Array>",
    }
}

fn arguments(n: usize) -> String {
    (0..n)
        .map(|i| format!("x{i}"))
        .collect::<Vec<_>>()
        .join(", ")
}

fn wrapper(code: &mut String, e: &Export, i: usize) {
    writeln!(code, "function $entry{i}({}) {{", arguments(e.inputs.len())).unwrap();
    let mutable = e
        .inputs
        .iter()
        .enumerate()
        .filter_map(|(i, t)| {
            matches!(t, Input::Fixed { mutable: true, .. }).then_some(format!("x{i}"))
        })
        .collect::<Vec<_>>();
    let mut args = vec![];
    for (k, ty) in e.inputs.iter().enumerate() {
        match ty {
            Input::Scalar(t) => {
                writeln!(code, "$number(\"{t:?}\", x{k});").unwrap();
                args.push(format!("x{k}"));
            }
            Input::Fixed {
                length,
                byte,
                mutable: m,
            } => {
                let x = format!("x{k}");
                for other in &mutable {
                    if other != &x {
                        writeln!(code, "$disjoint({x}, {other});").unwrap();
                    }
                }
                args.push(format!("$buffer({x}, {length}, {byte}, {m})"));
            }
            Input::Blocks { length } => {
                args.push(format!("$blocks(x{k}, {length}, [{}])", mutable.join(",")))
            }
        }
    }
    let ret = if e.result.is_some() { "return " } else { "" };
    writeln!(code, "{ret}$f{}({}); }}", e.id, args.join(", ")).unwrap();
}

pub fn lower(unit: &Checked) -> Result<(String, String), String> {
    let mut code = String::from(include_str!("procedures/runtime.js"));
    code.push_str(include_str!("procedures/buffers.js"));
    code.push_str("const $constants = [];\n");
    for (id, f) in unit.functions() {
        let params = arguments(f.args);
        writeln!(
            code,
            "function $f{id}({params}) {{ const v = [undefined, {params}];"
        )
        .unwrap();
        statements(&mut code, &f.body, 0);
        code.push_str("}\n");
    }
    let mut exports = vec![];
    let mut types = String::new();
    for (i, e) in unit.exports().iter().enumerate() {
        js_tooling::validate_binding_name(&e.name).map_err(|e| e.to_string())?;
        wrapper(&mut code, e, i);
        exports.push(format!("$entry{i} as {}", e.name));
        let args = e
            .inputs
            .iter()
            .enumerate()
            .map(|(n, t)| format!("x{n}: {}", ts(t)))
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            types,
            "export function {}({args}): {};",
            e.name,
            e.result.map_or("void", scalar_type)
        )
        .unwrap();
    }
    writeln!(code, "export {{ {} }};", exports.join(", ")).unwrap();
    Ok((
        js_tooling::print_runtime_module(&code).map_err(|e| e.to_string())?,
        types,
    ))
}
