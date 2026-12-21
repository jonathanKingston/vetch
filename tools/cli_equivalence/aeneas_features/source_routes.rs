// Admission-only test against the libraries linked into the reviewed CLI.
// Stop at the worker boundary without supplying IR or running a proof.
use std::{env, fs, path::Path};

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    let [source, config, destination] = args.as_slice() else {
        panic!("expected source, bindings and output");
    };
    let bindings = fs::read(config).unwrap();
    let profile = ordinary::parse(&bindings).unwrap();
    let emit = if profile.compact_locals {
        control::aeneas::emit
    } else if profile.readable_locals {
        dispatch::aeneas::emit
    } else {
        ordinary::aeneas::emit
    };
    let mut selected = None;
    let result = emit(
        &fs::read(source).unwrap(),
        Path::new(destination),
        &bindings,
        true,
        |roots: &[String],
         hosts: &[String],
         policy: &str,
         _: Option<&[u8]>|
         -> Result<Vec<u8>, String> {
            assert!(hosts.is_empty());
            selected = Some((policy.to_owned(), roots.len()));
            Err("test stopped before extraction".into())
        },
    );
    assert_eq!(result.unwrap_err(), "test stopped before extraction");
    let (policy, count) = selected.expect("source admission did not reach the worker");
    println!("{policy} {count}");
}
