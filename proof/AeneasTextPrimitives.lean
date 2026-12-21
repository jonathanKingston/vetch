module
public import AeneasBorrowedText
public import CoreStringPatterns
@[expose] public section

/- Value semantics for the standard String and shared str operations.
   Borrowed outputs have their own width checks. The original loans
   still govern which receiver can supply a live observation. -/
namespace AeneasBorrowedText
open Aeneas.Std

def emptyString : Result String := .ok ""

def appendView (value : String) (view : Str) : Result String := do
  let tail ← toOwned view
  .ok (value ++ tail)

def part (rest : Option (List Char)) : Result (Option Str) := do
  match rest with
  | none => .ok none
  | some cs => do
    let view ← borrowOwned (String.ofList cs)
    .ok (some view)

def stripPrefix (view pattern : Str) : Result (Option Str) := do
  let text ← toOwned view
  let needle ← toOwned pattern
  part (CoreStringPatterns.strip needle.toList text.toList)

def stripSuffix (view pattern : Str) : Result (Option Str) := do
  let text ← toOwned view
  let needle ← toOwned pattern
  part (CoreStringPatterns.suffix needle.toList text.toList)

def splitOnce (view pattern : Str) : Result (Option (Str × Str)) := do
  let text ← toOwned view
  let needle ← toOwned pattern
  match CoreStringPatterns.splitOnce needle.toList text.toList with
  | none => .ok none
  | some (left, right) =>
    let a ← borrowOwned (String.ofList left)
    let b ← borrowOwned (String.ofList right)
    .ok (some (a,b))

theorem append_chars {view : Str} {tail : String} (value : String)
    (h : toOwned view = .ok tail) : appendView value view = .ok (value ++ tail) := by
  simp [appendView, h]

theorem refuse_bad_bytes {view : Str} (bad : decode view = none)
    (value : String) (pattern : Str) :
    appendView value view = .fail .undef ∧ stripPrefix view pattern = .fail .undef ∧
    stripSuffix view pattern = .fail .undef ∧ splitOnce view pattern = .fail .undef := by
  simp [appendView, stripPrefix, stripSuffix, splitOnce, toOwned, bad]

variable {view pattern : Str} {text needle : String}
  (input : toOwned view = .ok text) (pat : toOwned pattern = .ok needle)

include input pat in
theorem remove_prefix (rest : List Char)
    (found : text.toList = needle.toList ++ rest) :
    stripPrefix view pattern = part (some rest) := by
  simp [stripPrefix, input, pat, (CoreStringPatterns.strip_iff ..).mpr found]

include input pat in
theorem remove_suffix (rest : List Char)
    (found : text.toList = rest ++ needle.toList) :
    stripSuffix view pattern = part (some rest) := by
  simp [stripSuffix, input, pat, (CoreStringPatterns.suffix_iff ..).mpr found]

include input pat in
theorem first_split {left right : List Char} {a b : Str}
    (found : CoreStringPatterns.splitOnce needle.toList text.toList = some (left,right))
    (ha : borrowOwned (String.ofList left) = .ok a)
    (hb : borrowOwned (String.ofList right) = .ok b) :
    splitOnce view pattern = .ok (some (a,b)) ∧
    text.toList = left ++ needle.toList ++ right ∧
    ∀ n < left.length, CoreStringPatterns.strip needle.toList (text.toList.drop n) = none := by
  refine ⟨?_, CoreStringPatterns.first_match _ _ _ _ found⟩
  simp [splitOnce, input, pat, found, ha, hb]

include input pat in
theorem no_split
    (miss : ∀ n ≤ text.toList.length,
      CoreStringPatterns.strip needle.toList (text.toList.drop n) = none) :
    splitOnce view pattern = .ok none := by
  simp [splitOnce, input, pat, (CoreStringPatterns.absent ..).mpr miss]

end AeneasBorrowedText

#print axioms AeneasBorrowedText.append_chars
#print axioms AeneasBorrowedText.refuse_bad_bytes
#print axioms AeneasBorrowedText.remove_prefix
#print axioms AeneasBorrowedText.remove_suffix
#print axioms AeneasBorrowedText.first_split
#print axioms AeneasBorrowedText.no_split
