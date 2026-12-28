# Generics and traits in the default emitter

The [shared LLBC frontend](src/llbc_specialization.rs) checks generic calls
reachable from selected roots. It validates local trait evidence, uses
[monomorphisation](src/monomorphise.rs) for static dispatch and checks
the resulting private shared borrows before Core lowering. Generic
declarations elsewhere in the input do not by themselves select this path.

## Design

- **Where it happens.** The emitter works from generic LLBC. The same
  extraction can feed Aeneas, whose proofs can quantify over trait instances.
  A public root must be a monomorphic wrapper.
- **Instances.** Starting from every local monomorphic function, each call to a
  local generic function becomes a call to a fresh private declaration: the callee
  with its type parameters and trait clauses substituted. Instances are keyed by
  callee and arguments with lifetimes erased, so each `(function, arguments)` pair
  is emitted once, and generic recursion reuses its own instance. A cap of 512
  instances stops polymorphic recursion. Generic originals are not emitted.
- **Static dispatch.** A trait method call names a trait reference. Once the
  clause is substituted, the reference is a source impl (`TraitImpl`), and the call
  becomes a direct call to that impl's method. This covers required methods,
  inherited default methods (instantiated with `Self` and the impl), overriding
  methods, methods with their own type parameters, associated functions without
  `self`, and supertrait methods (`ParentClause`, resolved through the impl's
  implied trait references).
- **Generic structs.** After functions are instantiated, every reference to a
  local generic struct in an emitted signature or body is replaced by a
  monomorphic copy of the struct, one per argument list, with its field types
  substituted. The copies keep the struct's name and fields, so JS records and
  declarations are unchanged in shape.
- **Shared borrows of records.** The [borrow check](src/llbc_specialization/readonly.rs)
  limits these specializations to scoped shared borrows of flat private
  products. Their fields cannot change, identities cannot be inspected and
  references cannot escape through the result.
- **What JS cannot tell apart.** Values keep their existing representations, so
  instances differ only where Rust semantics differ, for example checked `u32`
  versus `i32` arithmetic. Identical instances, such as `pick::<u32>` and
  `pick::<bool>`, are not yet merged.

## Accepted

- Private generic functions over the existing value types (`u32`, `i32`, `f64`,
  `bool`, records), with trait bounds from local traits.
- Local traits and impls as listed above, called through bounds or directly,
  including generic impls such as `impl<T: Size + Copy> Shape for Tile<T>` and
  local traits implemented for primitive types.
- Generic structs whose substituted fields are accepted record field types,
  including as public results.

## Refused, with a compiler error

- Public generic roots require a monomorphic wrapper. The diagnostic is
  `generic units require public monomorphic roots`.
- Unsupported parameters produce `unsupported specialization parameters or const generics`.
- Dynamic dispatch fails with `dyn Trait dispatch is outside scalar Core`.
- Generic dispatch must use a local trait or the checked primitive `Copy`
  marker. The [trait validator](src/llbc_specialization/traits.rs) checks
  clause, argument and implementation identities.
- A generic record must have an admitted concrete layout. This path
  accepts flat scalar fields.

## Checks

- `tools/generics.rs` is compiled to JS and compared with native Rust by
  `tools/generics.mjs`. Run `python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case generics`
  for the default compiler and direct-unit checks.
- `tools/generic_export.rs`, `tools/const_generic.rs` and `tools/dyn_trait.rs`
  check the refusals.
- `proof/GenericsDispatch.lean` proves, over the Aeneas extraction of
  `tools/generics.rs`, that instance passing reduces to the same direct impl calls
  the emitter generates, including inherited defaults, overrides, supertraits and
  method-level generics. It also proves `pick` independent of its instance, the
  value and overflow bound of `square_total`, and, for every `Shape` instance, the
  result of the generically recursive `repeat`.
