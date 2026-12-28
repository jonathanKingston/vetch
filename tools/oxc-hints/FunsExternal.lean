module
public import Aeneas
public import OxcHints.Types

@[expose] public section
open Aeneas Aeneas.Std

/-- Model the one external call in this extraction. Rust's optimizer may
    use the hint to change code layout. Its observable result is unit. -/
@[rust_fun "core::hint::cold_path"]
def core.hint.cold_path : Result Unit := .ok ()
