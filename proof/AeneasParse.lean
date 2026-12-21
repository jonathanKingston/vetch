module
public import Aeneas
public import AeneasBorrowedText
public import TextParse
@[expose] public section

/- A model of `str::parse::<u32>()` and `str::parse::<i32>()` (Rust's
   `from_str_radix` with radix 10), on the code units of the text.

   Rust reads UTF-8 bytes; the emitted JavaScript reads UTF-16 code units.
   An optional leading `+` (or, for `i32`, `-`) is followed by at least one
   ASCII digit and nothing else, and the value must fit the type. Every unit
   of a non-ASCII character is at least 128 in both encodings, so it is never
   a sign or a digit and both readings agree (`parse_encoded`).

   The certifier links the `FromStr` implementations Aeneas leaves opaque to
   `fromStrU32`/`fromStrI32` (see `bind_parse` in
   tools/certify_aeneas_units.py); `ParseIntError` becomes `Unit`, since the
   only supported use, `unwrap_or`, discards it. -/
namespace AeneasParse
open Aeneas Aeneas.Std TextParse

/-! ## UTF-8 bytes -/

def utf8Units (c : Char) : List Nat := (String.utf8EncodeChar c).map UInt8.toNat

theorem utf8_ascii (c : Char) (h : c.toNat < 128) : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  have hv : c.val.toNat < 128 := h
  have e : c.utf8Size = 1 := by
    simp only [Char.utf8Size]; rw [ite_eq_left]; rw [UInt32.le_iff_toNat_le]; simp; omega
  rw [String.utf8EncodeChar_eq_singleton e]
  congr 1

theorem utf8_exact : AsciiExact utf8Units where
  ascii c h := by
    rw [utf8Units, utf8_ascii c h]
    simp only [List.map_cons, List.map_nil, UInt8.toNat_ofNat']
    congr 1
    omega
  other c h := by
    have hv : 128 ≤ c.val.toNat := h
    refine ⟨((String.utf8EncodeChar c)[0]'(by simp; exact Char.utf8Size_pos c)).toNat, ?_, ?_⟩
    · exact List.mem_map_of_mem (List.getElem_mem _)
    · unfold String.utf8EncodeChar
      simp only [show ¬ c.val.toNat ≤ 127 by omega, ↓reduceIte]
      split <;> [skip; split] <;> simp <;> omega

theorem char_ofNat_ascii (y : Nat) (h : y < 128) : (Char.ofNat y).toNat = y := by
  have hv : y.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  exact BitVec.toNat_ofNatLT ..

/-- The bytes of a `&str` as numbers. -/
def units (view : Str) : List Nat := view.val.map (·.val)

theorem units_bytes (view : Str) : (AeneasBorrowedText.bytes view).data.toList.map UInt8.toNat = units view := by
  simp only [AeneasBorrowedText.bytes, units, Array.toList_map, List.map_map]
  apply List.map_congr_left
  intro x _
  have := x.hBounds
  simp

theorem toByteArray_units (s : String) :
    s.toByteArray.data.toList.map UInt8.toNat = s.toList.flatMap utf8Units := by
  rw [← String.utf8Encode_toList]
  simp [List.utf8Encode, List.map_flatMap]
  rfl

/-- An all-ASCII byte view is valid UTF-8. -/
theorem decode_ascii (view : Str) (h : ∀ y ∈ units view, y < 128) :
    (AeneasBorrowedText.decode view).isSome := by
  unfold AeneasBorrowedText.decode String.fromUTF8?
  rw [dite_eq_left]
  · rfl
  refine ⟨(units view).map Char.ofNat, ?_⟩
  have key : ∀ ys : List Nat, (∀ y ∈ ys, y < 128) →
      (ys.map Char.ofNat).flatMap String.utf8EncodeChar = ys.map UInt8.ofNat := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro hy
      have hy0 := hy y (by simp)
      simp only [List.map_cons, List.flatMap_cons]
      rw [ih (fun z hz => hy z (by simp [hz])), utf8_ascii _ (by rw [char_ofNat_ascii y hy0]; omega),
        char_ofNat_ascii y hy0]
      rfl
  rw [List.utf8Encode, key _ h]
  apply ByteArray.ext
  simp [AeneasBorrowedText.bytes, units, List.data_toByteArray]

/-- What Rust parses from a `&str` is what parsing its decoded text gives. -/
theorem parse_view (signed : Bool) (view : Str) :
    parse signed (units view) =
      parse signed (((AeneasBorrowedText.decode view).getD "").toList.map Char.toNat) := by
  cases hd : AeneasBorrowedText.decode view with
  | some text =>
    have := AeneasBorrowedText.decode_exact hd
    rw [Option.getD_some, ← units_bytes, ← this, toByteArray_units, parse_encoded utf8_exact]
  | none =>
    have : ∃ y ∈ units view, 128 ≤ y := by
      by_contra hn
      simp only [not_exists, not_and, not_le] at hn
      have := decode_ascii view hn
      simp [hd] at this
    obtain ⟨y, hy, hb⟩ := this
    rw [parse_none hy hb]
    simp [parse]

/-! ## The linked `FromStr` implementations -/

/-- `u32::from_str`. -/
def fromStrU32 (s : Str) : Result (core.result.Result U32 Unit) :=
  match parse false (units s) with
  | some n => if 0 ≤ n ∧ n ≤ 4294967295 then .ok (.Ok ⟨BitVec.ofNat 32 n.toNat⟩) else .ok (.Err ())
  | none => .ok (.Err ())

/-- `i32::from_str`. -/
def fromStrI32 (s : Str) : Result (core.result.Result I32 Unit) :=
  match parse true (units s) with
  | some n => if -2147483648 ≤ n ∧ n ≤ 2147483647 then .ok (.Ok ⟨BitVec.ofInt 32 n⟩) else .ok (.Err ())
  | none => .ok (.Err ())

end AeneasParse
