module
public import Aeneas
@[expose] public section

namespace AeneasBorrowedText
open Aeneas.Std

def bytes (view : Str) : ByteArray :=
  ⟨view.val.toArray.map (fun byte => UInt8.ofNat byte.val)⟩

def decode (view : Str) : Option String :=
  String.fromUTF8? (bytes view)

theorem decode_exact {view : Str} {text : String} (h : decode view = some text) :
    text.toByteArray = bytes view := by
  unfold decode String.fromUTF8? at h
  split at h
  · cases h
    rfl
  · contradiction

theorem decode_refuses_invalid {view : Str} (h : ¬ (bytes view).IsValidUTF8) :
    decode view = none := by
  simp [decode, String.fromUTF8?, h]

theorem toStr_values (text : String) (bound : text.toByteArray.size ≤ U32.max) :
    (Slice.val (Aeneas.Std.toStr text bound)).map (fun byte => byte.val) =
      text.toByteArray.toList.map UInt8.toNat := by
  rw [Aeneas.Std.toStr, Slice.from_val, List.map_map]
  rfl

def isEmpty (view : Str) : Result Bool :=
  .ok (view.val.isEmpty)

def toOwned (view : Str) : Result String :=
  match decode view with
  | some text => .ok text
  | none => .fail .undef

-- Replacement is literal, left to right and non-overlapping. Rust matches
-- the empty string at scalar boundaries, including both ends of the input.
def replaceNonempty (first : Char) (rest value : List Char) : Nat → List Char → List Char
  | 0, input => input
  | _ + 1, [] => []
  | fuel + 1, c :: cs =>
    if first = c ∧ cs.take rest.length = rest then
      value ++ replaceNonempty first rest value fuel (cs.drop rest.length)
    else c :: replaceNonempty first rest value fuel cs

def replaceChars (input needle value : List Char) : List Char :=
  match needle with
  | [] => value ++ input.flatMap (fun c => c :: value)
  | first :: rest => replaceNonempty first rest value input.length input

def replace (view pattern replacement : Str) : Result String := do
  let text ← toOwned view
  let needle ← toOwned pattern
  let value ← toOwned replacement
  .ok (String.ofList (replaceChars text.toList needle.toList value.toList))

theorem empty_pattern (input value : List Char) :
    replaceChars input [] value = value ++ input.flatMap (fun c => c :: value) := rfl

theorem starts_with_pattern (first : Char) (rest tail value : List Char) :
    replaceChars (first :: (rest ++ tail)) (first :: rest) value =
      value ++ replaceNonempty first rest value (rest ++ tail).length tail := by
  simp [replaceChars, replaceNonempty]

example : replaceChars ['a','a','a','a','a'] ['a','a'] ['$','&'] =
    ['$','&','$','&','a'] := by decide +kernel
example : replaceChars ['é','🍂'] [] ['!'] = ['!','é','!','🍂','!'] := by decide +kernel
example : replaceChars [] [] ['!'] = ['!'] := by decide +kernel

-- A Rust String owns valid UTF-8. The canonical view preserves every byte
-- and uses the source usize bound rather than the narrower literal helper.
def ownedBytes (text : String) : List U8 :=
  text.toByteArray.toList.map fun byte => ⟨⟨byte.toNat, byte.toNat_lt⟩⟩

def borrowOwned (text : String) : Result Str :=
  if fits : (ownedBytes text).length ≤ Usize.max then
    .ok (Slice.from (ownedBytes text) fits)
  else
    .fail .undef

theorem borrowOwned_bytes {text : String} {view : Str}
    (accepted : borrowOwned text = .ok view) :
    view.val.map (fun byte => byte.val) = text.toByteArray.toList.map UInt8.toNat := by
  unfold borrowOwned at accepted
  split at accepted
  · rw [← Result.ok_injective accepted, Slice.from_val, ownedBytes, List.map_map]
    rfl
  · exact (fail_not_ok accepted).elim

theorem borrowOwned_accepts {text : String}
    (fits : text.toByteArray.toList.length ≤ Usize.max) :
    ∃ view, borrowOwned text = .ok view := by
  have bound : (ownedBytes text).length ≤ Usize.max := by
    simpa only [ownedBytes, List.length_map] using fits
  exact ⟨Slice.from _ bound, by simp only [borrowOwned, dite_eq_left bound]⟩

-- Rust char::is_whitespace uses Unicode White_Space, including NEL and
-- excluding the BOM. Compare code points explicitly to keep the model pinned.
def whitespace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
  (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 ||
  n == 8287 || n == 12288

def trimString (text : String) : String :=
  String.ofList ((text.toList.dropWhile whitespace).reverse.dropWhile whitespace).reverse

def trim (view : Str) : Result Str := do
  let text ← toOwned view
  let result := trimString text
  if bound : result.toByteArray.size ≤ U32.max then
    .ok (Aeneas.Std.toStr result bound)
  else
    .fail .undef

private theorem list_bytes (bs : ByteArray) : bs.toList = bs.data.toList := by
  have loop (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
    fun_induction ByteArray.toList.loop bs i r with
    | case1 i r h ih =>
      have hi : i < bs.data.size := h
      rw [ih, List.drop_eq_getElem_cons (by simpa using hi : i < bs.data.toList.length)]
      have read : bs.get! i = bs.data[i] := by
        cases bs
        simp_all only [ByteArray.get!, getElem!_pos]
      simp [read]
    | case2 i r h =>
      have hi : bs.data.size ≤ i := Nat.le_of_not_gt h
      rw [List.drop_eq_nil_of_le (by simpa using hi)]
      simp
  unfold ByteArray.toList
  simpa using loop 0 []

-- Decoding and then borrowing a Rust string preserves its complete slice.
-- The input slice supplies the usize bound, including on 64-bit targets.
theorem borrowOwned_of_decode {view : Str} {text : String} (h : decode view = some text) :
    borrowOwned text = .ok view := by
  have roundTrip (b : U8) :
      (⟨⟨(UInt8.ofNat b.val).toNat, (UInt8.ofNat b.val).toNat_lt⟩⟩ : U8) = b := by
    apply UScalar.eq_of_val_eq
    change (UInt8.ofNat b.val).toNat = b.val
    exact Nat.mod_eq_of_lt b.hmax
  have content : ownedBytes text = view.val := by
    rw [ownedBytes, decode_exact h, list_bytes]
    simp only [bytes, Array.toList_map, List.map_map, Function.comp_def, roundTrip]
    exact List.map_id _
  rw [borrowOwned, content, dite_eq_left view.property]
  exact congrArg (fun v : Str => Result.ok v) (Slice.val_from view view.property)

-- Copying a literal reads all its UTF-8 bytes, including embedded NULs.
theorem toOwned_literal (text : String) (fits : text.toByteArray.size ≤ U32.max) :
    toOwned (Aeneas.Std.toStr text fits) = .ok text := by
  have raw : bytes (Aeneas.Std.toStr text fits) = text.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp only [bytes, Array.toList_map]
    rw [show (fun byte : U8 => UInt8.ofNat byte.val) = UInt8.ofNat ∘ (fun byte : U8 => byte.val) from rfl,
        ← List.map_map, toStr_values, List.map_map, list_bytes]
    simp [Function.comp_def]
  simp [toOwned, decode, raw, String.fromUTF8?, text.isValidUTF8]

-- The boundary copies the contents of the selected view. The size check
-- belongs to the pinned trim operation, before conversion to an owned result.
theorem trim_projection {view : Str} {text : String} (h : decode view = some text)
    (fits : (trimString text).toByteArray.size ≤ U32.max) :
    (do toOwned (← trim view)) = .ok (trimString text) := by
  have result : trim view = .ok (Aeneas.Std.toStr (trimString text) fits) := by
    have bound := fits
    rw [String.size_toByteArray] at bound
    simp [trim, toOwned, h, bound]
  rw [result]
  simp [toOwned_literal]

-- Contents can cross the value boundary after either arm. These claims
-- assume the two checked inputs decoded successfully, independent of which
-- arm the caller selects. No heap identity or escaping reference is needed.
theorem choice_content (flag : Bool) {a b : Str} {x y : String}
    (ha : decode a = some x) (hb : decode b = some y) :
    toOwned (if flag then a else b) = .ok (if flag then x else y) := by
  cases flag <;> simp [toOwned, ha, hb]

theorem choice_bytes (flag : Bool) {a b : Str} {x y : String}
    (ha : decode a = some x) (hb : decode b = some y) :
    (if flag then x else y).toByteArray = bytes (if flag then a else b) := by
  cases flag
  · exact decode_exact hb
  · exact decode_exact ha

end AeneasBorrowedText

#print axioms AeneasBorrowedText.decode_exact
#print axioms AeneasBorrowedText.decode_refuses_invalid
#print axioms AeneasBorrowedText.toStr_values

#print axioms AeneasBorrowedText.borrowOwned_bytes
#print axioms AeneasBorrowedText.borrowOwned_accepts

#print axioms AeneasBorrowedText.toOwned_literal
#print axioms AeneasBorrowedText.trim_projection
#print axioms AeneasBorrowedText.choice_content
#print axioms AeneasBorrowedText.choice_bytes
