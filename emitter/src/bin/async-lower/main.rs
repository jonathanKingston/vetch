//! Checked source frontend for the async experiment. The pinned extractor
//! cannot represent coroutines. Reduce only the supported pure syntax to
//! ordinary Rust functions for Charon, Aeneas and the shared LLBC compiler.
//! This command has no JavaScript printer.
mod sequence;
mod suspension;

use llbc_emit_js::{publication, sha256_hex};
use serde_json::{Value, json};
use std::{collections::BTreeSet, env, fs, path::PathBuf, process::ExitCode};
use suspension::Kind;
use syn::{Expr, FnArg, Item, Pat, ReturnType, Stmt, Type};

type Result<T> = std::result::Result<T, String>;
const VALUE: &str = "expected a closed u32 expression with literal wrapping operations";
const SIGNATURE: &str = "expected a safe public function taking and returning u32";

fn identifier(id: &syn::Ident) -> Result<String> {
    let name = id.to_string();
    if name == "then"
        || name == "_"
        || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err("unsupported async identifier".into());
    }
    Ok(name)
}

fn word(ty: &Type) -> bool {
    matches!(ty, Type::Path(t) if t.qself.is_none() && t.path.is_ident("u32"))
}

fn argument(f: &syn::ItemFn, receiver: bool) -> Result<String> {
    let s = &f.sig;
    if s.inputs.len() != 1 || !matches!(&s.output, ReturnType::Type(_,ty) if word(ty)) {
        return Err(SIGNATURE.into());
    }
    input(&s.inputs[0], receiver)
}

fn immutable(pat: &Pat) -> Option<&syn::Ident> {
    let Pat::Ident(binding) = pat else {
        return None;
    };
    (binding.attrs.is_empty()
        && binding.by_ref.is_none()
        && binding.mutability.is_none()
        && binding.subpat.is_none())
    .then_some(&binding.ident)
}

fn input(parameter: &FnArg, receiver: bool) -> Result<String> {
    let FnArg::Typed(p) = parameter else {
        return Err(SIGNATURE.into());
    };
    if !p.attrs.is_empty()
        || if receiver {
            !matches!(&*p.ty, Type::Path(t) if t.qself.is_none() && t.path.is_ident("Receiver"))
        } else {
            !word(&p.ty)
        }
    {
        return Err(SIGNATURE.into());
    }
    identifier(immutable(&p.pat).ok_or(SIGNATURE)?)
}

fn literal(expr: &Expr) -> Result<u32> {
    if let Expr::Lit(lit) = expr
        && lit.attrs.is_empty()
        && let syn::Lit::Int(n) = &lit.lit
        && matches!(n.suffix(), "" | "u32")
    {
        return n.base10_parse().map_err(|e| format!("{VALUE}: {e}"));
    }
    Err(VALUE.into())
}

fn standard(path: &syn::Path, name: &str) -> bool {
    let parts = &path.segments;
    parts.len() == 3
        && parts
            .iter()
            .all(|x| matches!(x.arguments, syn::PathArguments::None))
        && (parts[0].ident == "std" || parts[0].ident == "core")
        && parts[1].ident == "future"
        && parts[2].ident == name
}

#[derive(Default)]
struct ValuePlan {
    ops: Vec<(&'static str, u32)>,
    await_after: Option<usize>,
    await_binding: Option<String>,
}

impl ValuePlan {
    // Every value operation is pure and total. When a local child is
    // in scope it must be moved into exactly one await at the leaf.
    fn read(&mut self, e: &Expr, arg: &str, child: Option<&str>) -> Result<()> {
        match e {
            Expr::Path(p)
                if child.is_none()
                    && p.attrs.is_empty()
                    && p.qself.is_none()
                    && p.path.is_ident(arg) =>
            {
                Ok(())
            }
            Expr::Paren(p) if p.attrs.is_empty() => self.read(&p.expr, arg, child),
            Expr::Await(a) if a.attrs.is_empty() && self.await_after.is_none() => {
                if let Some(local) = child {
                    if !matches!(&*a.base, Expr::Path(p) if p.attrs.is_empty()
                        && p.qself.is_none() && p.path.is_ident(local))
                    {
                        return Err("expected a move of the local future".into());
                    }
                    self.await_after = Some(0);
                    return Ok(());
                }
                let Expr::Call(c) = &*a.base else {
                    return Err("unsupported await source".into());
                };
                let Expr::Path(f) = &*c.func else {
                    return Err("unsupported future constructor".into());
                };
                if !f.attrs.is_empty()
                    || f.qself.is_some()
                    || !standard(&f.path, "ready")
                    || !c.attrs.is_empty()
                    || c.args.len() != 1
                {
                    return Err("expected the standard ready future".into());
                }
                self.await_after = Some(0);
                self.read(&c.args[0], arg, None)?;
                self.await_after = Some(self.ops.len());
                Ok(())
            }
            Expr::MethodCall(m)
                if m.attrs.is_empty() && m.turbofish.is_none() && m.args.len() == 1 =>
            {
                let op = match m.method.to_string().as_str() {
                    "wrapping_add" => "wrapping_add",
                    "wrapping_sub" => "wrapping_sub",
                    "wrapping_mul" => "wrapping_mul",
                    _ => return Err(VALUE.into()),
                };
                let n = literal(&m.args[0])?;
                self.read(&m.receiver, arg, child)?;
                self.ops.push((op, n));
                Ok(())
            }
            _ => Err(VALUE.into()),
        }
    }

    fn bind_await(
        &mut self,
        local: &syn::Local,
        tail: &Expr,
        arg: &str,
        receiver: bool,
    ) -> Result<Kind> {
        const BINDING: &str = "expected a single immutable binding of an await result";
        let binding = identifier(immutable(&local.pat).ok_or(BINDING)?)?;
        let init = local.init.as_ref().ok_or(BINDING)?;
        if !local.attrs.is_empty()
            || init.diverge.is_some()
            || !matches!(&*init.expr, Expr::Await(_))
        {
            return Err(BINDING.into());
        }
        // Read the initializer before introducing a shadowing name. The
        // continuation must consume that u32 and cannot await again.
        self.read(&init.expr, arg, receiver.then_some(arg))?;
        self.read(tail, &binding, None)?;
        self.await_binding = Some(binding);
        Ok(if receiver {
            Kind::Controlled
        } else {
            Kind::Ready
        })
    }

    fn operations(&self) -> Value {
        Value::Array(
            self.ops
                .iter()
                .map(|(op, n)| json!({"op":op,"operand":n}))
                .collect(),
        )
    }

    fn emit(&self, name: &str) -> String {
        let mut body = String::from("x");
        for (op, n) in &self.ops {
            body.push_str(&format!(".{op}({n})"));
        }
        format!("pub fn {name}(x: u32) -> u32 {{ {body} }}\n")
    }
}

fn task(
    f: &syn::ItemFn,
    child: Option<&suspension::Child<'_>>,
    receiver: bool,
) -> Result<(Kind, Option<String>, ValuePlan)> {
    if !receiver && f.sig.inputs.is_empty() && suspension::never(f) {
        return Ok((Kind::Never, None, ValuePlan::default()));
    }
    let arg = argument(f, receiver)?;
    let mut plan = ValuePlan::default();
    let kind = match f.block.stmts.as_slice() {
        [Stmt::Expr(expr, None)] if receiver => {
            if f.sig.asyncness.is_none() {
                return Err("the owned Receiver must be awaited".into());
            }
            plan.read(expr, &arg, Some(&arg))?;
            Kind::Controlled
        }
        [Stmt::Expr(expr, None)] => {
            plan.read(expr, &arg, None)?;
            if plan.await_after.is_some() {
                Kind::Ready
            } else {
                Kind::NoAwait
            }
        }
        [Stmt::Local(local), Stmt::Expr(tail, None)] if f.sig.asyncness.is_some() => {
            // A sibling task may use a custom child while this function
            // binds the result of a standard ready future.
            let init = local.init.as_ref().map(|init| init.expr.as_ref());
            if let (Some(child), Some(Expr::Struct(_))) = (child, init) {
                let binding = child.binding(local, &arg)?;
                plan.read(tail, &arg, Some(&binding))?;
                child.kind
            } else {
                plan.bind_await(local, tail, &arg, receiver)?
            }
        }
        _ => return Err(VALUE.into()),
    };
    Ok((kind, Some(arg), plan))
}

fn lower(source: &str) -> Result<(String, Value)> {
    let file = syn::parse_file(source).map_err(|e| format!("async Rust syntax: {e}"))?;
    if !file.attrs.is_empty() || file.shebang.is_some() {
        return Err("async crates cannot change the compilation environment".into());
    }
    let mut names = BTreeSet::new();
    let mut tasks = vec![];
    let mut synchronous = vec![];
    let mut synchronous_ops = serde_json::Map::new();
    let mut model = String::new();
    let host: Item = syn::parse_quote!(
        use vetch_async_host::Receiver;
    );
    let receiver = file.items.first() == Some(&host);
    let (child, functions) = if receiver {
        (None, &file.items[1..])
    } else {
        suspension::declarations(&file.items)?
    };
    let mut used_child = false;
    for item in functions {
        let Item::Fn(f) = item else {
            return Err("async frontend requires closed function items".into());
        };
        let sig = &f.sig;
        if !matches!(f.vis, syn::Visibility::Public(_))
            || !f.attrs.is_empty()
            || sig.constness.is_some()
            || !matches!(sig.safety, syn::Safety::Default)
            || sig.abi.is_some()
            || sig.variadic.is_some()
            || !sig.generics.params.is_empty()
            || sig.generics.where_clause.is_some()
        {
            return Err(SIGNATURE.into());
        }
        let name = identifier(&sig.ident)?;
        if !names.insert(name.clone()) {
            return Err("duplicate async export".into());
        }
        if sig.asyncness.is_some() {
            for suffix in ["step", "wake", "register"] {
                if !names.insert(format!("{name}_{suffix}")) {
                    return Err("duplicate async export".into());
                }
            }
            if receiver && sig.inputs.len() == 2 {
                let (code, description) = sequence::lower(f, &name)?;
                model.push_str(&code);
                tasks.push(description);
                continue;
            }
        }
        let (kind, arg, plan) = task(f, child.as_ref(), receiver)?;
        used_child |= matches!(kind, Kind::Passive | Kind::Wake);
        if kind != Kind::Never {
            model.push_str(&plan.emit(&name));
        }
        if sig.asyncness.is_some() {
            model.push_str(&kind.functions(&name));
            let mut description =
                json!({"name":name,"input":arg,"kind":kind.label(),"ops":plan.operations()});
            if kind == Kind::Ready {
                description["await_after"] = json!(plan.await_after);
            }
            if let Some(binding) = plan.await_binding {
                description["await_binding"] = json!(binding);
            }
            tasks.push(description);
        } else {
            if kind != Kind::NoAwait {
                return Err("await requires an async function".into());
            }
            synchronous_ops.insert(name.clone(), plan.operations());
            synchronous.push(name);
        }
    }
    if child.is_some() && !used_child {
        return Err("unused Future declaration".into());
    }
    if tasks.is_empty() {
        return Err("expected at least one async function".into());
    }
    Ok((
        model,
        json!({"schema":1,"source_sha256":sha256_hex(source),"tasks":tasks,"synchronous":synchronous,"synchronous_ops":synchronous_ops}),
    ))
}

fn run() -> Result<()> {
    let args = env::args_os()
        .skip(1)
        .map(PathBuf::from)
        .collect::<Vec<_>>();
    let [source, target, report] = args.as_slice() else {
        return Err("usage: async-lower INPUT.rs MODEL.rs PLAN.json".into());
    };
    let data = fs::read_to_string(source).map_err(|e| e.to_string())?;
    let (model, plan) = lower(&data)?;
    let plan = serde_json::to_string_pretty(&plan).map_err(|e| e.to_string())?;
    publication::write_new(&[(target.clone(), model), (report.clone(), plan)])
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("Async lowering refused: {error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests;
