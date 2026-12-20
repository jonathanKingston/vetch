module
public import Aeneas
public import AeneasBorrowedText
@[expose] public section

/-!
# A model of Rust's `BTreeMap` for equality-only use

Aeneas leaves `alloc::collections::btree::map::BTreeMap`, its `new`,
`contains_key`, `len` and `insert`, and the `String`/`str` borrow and
comparison they call, as axioms. A fixture that uses a map replaces exactly
those axioms in the generated file with the definitions below, so that a
certificate about the Rust function has content.

The model keeps the entries in insertion order, with distinct keys under the
map's own `Ord::cmp`. Rust keeps them sorted instead, but none of the modelled
operations observes the order: `contains_key` and `len` read membership and
size, and `insert` returns the previous value of an equal key, keeps that key
and replaces its value, or adds the pair. Ordering, iteration and removal are
not modelled. `cmp` is called through the instances the source passes, so the
model holds for any key type whose `cmp` is defined (below for `String` and
`str`, byte-wise as in Rust).
-/
namespace AeneasTextMap
open Aeneas Aeneas.Std

/-- The entries, oldest first. -/
abbrev Map (K V : Type) : Type := List (K × V)

def new (K V : Type) : Result (Map K V) := .ok ([] : List (K × V))

/-- The value of the entry whose key, borrowed, `cmp` calls equal to `key`. -/
def find {K Q V : Type} (borrow : K → Result Q) (cmp : Q → Q → Result Ordering) (key : Q) :
    List (K × V) → Result (Option V)
  | [] => .ok none
  | (k, v) :: rest => do
    let q ← borrow k
    let o ← cmp q key
    if o = .eq then .ok (some v) else find borrow cmp key rest

def containsKey {K Q V : Type} (borrow : K → Result Q) (cmp : Q → Q → Result Ordering)
    (m : Map K V) (key : Q) : Result Bool := do
  let found ← find borrow cmp key m
  .ok found.isSome

def len {K V : Type} (m : Map K V) : Result Usize :=
  if h : List.length m < 2 ^ UScalarTy.Usize.numBits then .ok (Usize.ofNatCore _ h)
  else .fail .integerOverflow

/-- Rust's `insert`: an equal key keeps its place and its original key. -/
def insertIn {K V : Type} (cmp : K → K → Result Ordering) (key : K) (value : V) :
    List (K × V) → Result (Option V × List (K × V))
  | [] => .ok (none, [(key, value)])
  | (k, v) :: rest => do
    let o ← cmp k key
    if o = .eq then .ok (some v, (k, value) :: rest)
    else do
      let r ← insertIn cmp key value rest
      .ok (r.1, (k, v) :: r.2)

def insert {K V : Type} (cmp : K → K → Result Ordering) (m : Map K V) (key : K) (value : V) :
    Result (Option V × Map K V) :=
  insertIn cmp key value m

/-! ## Keys -/

/-- Rust's `Ord` on `str` and `String`: lexicographic on the UTF-8 bytes. -/
def compareBytes : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: rest, b :: others => if a < b then .lt else if b < a then .gt else compareBytes rest others

def strBytes (view : Str) : List Nat := view.val.map (·.val)

def compareStr (a b : Str) : Result Ordering := .ok (compareBytes (strBytes a) (strBytes b))

def compareString (a b : String) : Result Ordering :=
  .ok (compareBytes (a.toByteArray.toList.map UInt8.toNat) (b.toByteArray.toList.map UInt8.toNat))

def equalStr (a b : Str) : Result Bool := do
  let o ← compareStr a b
  .ok (o == .eq)
def partialStr (a b : Str) : Result (Option Ordering) := do
  let o ← compareStr a b
  .ok (some o)
def equalString (a b : String) : Result Bool := do
  let o ← compareString a b
  .ok (o == .eq)
def partialString (a b : String) : Result (Option Ordering) := do
  let o ← compareString a b
  .ok (some o)

/-- `String: Borrow<str>`: the same bytes. -/
def borrowString (text : String) : Result Str :=
  if h : text.toByteArray.size ≤ U32.max then .ok (toStr text h) else .fail .integerOverflow

theorem compareBytes_eq : ∀ (a b : List Nat), compareBytes a b = .eq ↔ a = b
  | [], [] => by simp [compareBytes]
  | [], _ :: _ => by simp [compareBytes]
  | _ :: _, [] => by simp [compareBytes]
  | x :: xs, y :: ys => by
    have ih := compareBytes_eq xs ys
    by_cases h1 : x < y
    · simp only [compareBytes, h1, ite_true, List.cons.injEq, reduceCtorEq, false_iff]; omega
    · by_cases h2 : y < x
      · simp only [compareBytes, h1, h2, ite_true, ite_false, List.cons.injEq, reduceCtorEq, false_iff]; omega
      · have : x = y := by omega
        subst this
        simp only [compareBytes, h1, ite_false, ih, List.cons.injEq, true_and]

end AeneasTextMap
