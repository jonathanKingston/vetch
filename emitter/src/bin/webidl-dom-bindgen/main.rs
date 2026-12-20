//! Generate the checked js-dom surface from pinned DOM, HTML, UI Events,
//! CSSOM View, Geometry, Fetch, CSSOM, HR Time and Console IDL.
mod bindings;
mod dictionary;
mod idl;
mod javascript;
mod policy;
mod table;

use std::{error::Error, fs, path::Path};

fn main() -> Result<(), Box<dyn Error>> {
    let [input, output]: [_; 2] = std::env::args_os()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: webidl-dom-bindgen WEBREF_DIRECTORY OUTPUT_DIRECTORY")?;

    let input = Path::new(&input);
    let sources = [
        "dom.idl",
        "html.idl",
        "uievents.idl",
        "cssom-view.idl",
        "geometry.idl",
        "pointerevents.idl",
        "fetch.idl",
        "cssom.idl",
        "hr-time.idl",
        "console.idl",
    ]
    .map(|name| {
        fs::read_to_string(input.join(name)).map(|source| (name, idl::normalize(name, &source)))
    });
    let sources = sources.into_iter().collect::<Result<Vec<_>, _>>()?;
    let sources = sources
        .iter()
        .map(|(file, source)| (*file, source.as_str()))
        .collect::<Vec<_>>();
    let idl = idl::Idl::parse(&sources)?;
    let bindings = policy::bindings(&idl)?;
    let dictionaries = policy::DICTIONARIES
        .iter()
        .map(|spec| dictionary::resolve(&idl, spec))
        .collect::<Result<Vec<_>, _>>()?;
    let javascript = javascript::generate(&idl, &bindings)?;

    let output = Path::new(&output);
    fs::create_dir_all(output)?;
    fs::write(
        output.join("webidl.rs"),
        bindings::rust(&bindings, &dictionaries),
    )?;
    fs::write(
        output.join("dom-idl-signatures.json"),
        bindings::contracts(&bindings),
    )?;
    fs::write(output.join("dom-idl.mjs"), javascript)?;
    fs::write(
        output.join("dom-idl-members.json"),
        bindings::members(&bindings),
    )?;
    fs::write(
        output.join("core-dom-hosts.json"),
        bindings::core_hosts(&bindings),
    )?;
    Ok(())
}
