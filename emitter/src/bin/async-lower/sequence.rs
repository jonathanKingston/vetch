//! Two owned receivers. The first payload is live across a second await.
//! Signal identities distinguish a late first notification from the second.
use super::{Result, identifier, input, word};
use serde_json::{Value, json};
use syn::{Ident, ItemFn, Pat, ReturnType, Stmt, parse_quote};

const INVALID: &str = "expected two ordered receiver awaits and a wrapping combination";

fn local(stmt: &Stmt) -> Result<&Ident> {
    let Stmt::Local(binding) = stmt else {
        return Err(INVALID.into());
    };
    let Pat::Ident(pat) = &binding.pat else {
        return Err(INVALID.into());
    };
    identifier(&pat.ident)?;
    Ok(&pat.ident)
}

pub(super) fn lower(f: &ItemFn, name: &str) -> Result<(String, Value)> {
    if !matches!(&f.sig.output, ReturnType::Type(_, ty) if word(ty)) {
        return Err(INVALID.into());
    }
    let first = input(&f.sig.inputs[0], true)?;
    let second = input(&f.sig.inputs[1], true)?;
    let [left, right, _] = &f.block.stmts[..] else {
        return Err(INVALID.into());
    };
    let a = local(left)?;
    let b = local(right)?;
    if first == second || a == b || a == &second {
        return Err(INVALID.into());
    }
    let x = syn::parse_str::<Ident>(&first).map_err(|_| INVALID)?;
    let y = syn::parse_str::<Ident>(&second).map_err(|_| INVALID)?;
    for combine in ["wrapping_add", "wrapping_sub"] {
        let method = Ident::new(combine, f.sig.ident.span());
        let block: syn::Block = parse_quote!({
            let #a = #x.await;
            let #b = #y.await;
            #a.#method(#b)
        });
        if block == *f.block {
            let plan = json!({"name":name,"kind":"sequence","input":[first,second],
                "combine":combine,"ops":[]});
            return Ok((functions(name, combine), plan));
        }
    }
    Err(INVALID.into())
}

fn functions(name: &str, combine: &str) -> String {
    // From signalled1, the next poll both consumes the first reply
    // and polls the second receiver. Waiting polls replace its waker.
    format!(
        "pub fn {name}(first: u32, second: u32) -> u32 {{ first.{combine}(second) }}
pub fn {name}_step(phase: u32, event: u32) -> u32 {{
    if phase == 0 {{
        if event == 0 {{ 1 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else if phase == 1 {{
        if event == 1 {{ 4 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else if phase == 4 {{
        if event == 0 {{ 5 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else if phase == 5 {{
        if event == 3 {{ 6 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else if phase == 6 {{
        if event == 0 {{ 2 }} else if event == 2 {{ 3 }} else {{ phase }}
    }} else {{ phase }}
}}
pub fn {name}_wake(phase: u32, event: u32) -> bool {{
    if phase == 1 {{ event == 1 }} else if phase == 5 {{ event == 3 }} else {{ false }}
}}
pub fn {name}_register(phase: u32, event: u32) -> bool {{
    if event == 0 {{
        if phase < 2 {{ true }} else if phase == 4 {{ true }} else {{ phase == 5 }}
    }} else {{ false }}
}}
"
    )
}
