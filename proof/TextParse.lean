module
@[expose] public section

/-!
# Decimal text, as Rust's `str::parse` reads it

A model of `str::parse::<u32>()` and `str::parse::<i32>()` (Rust's
`from_str_radix` with radix 10) on the code units of a text. An optional
leading `+` (or, for `i32`, `-`) is followed by at least one ASCII digit and
nothing else, and the value must fit the type.

Rust reads UTF-8 bytes; the emitted JavaScript reads UTF-16 code units. Every
unit of a non-ASCII character is at least 128 in both encodings, so it is
never a sign or a digit and both readings agree (`parse_encoded`): see
`AeneasParse.lean` for UTF-8 and `JsCoreParseHelper.lean` for UTF-16.
This file uses only Lean's core library.
-/
namespace TextParse

/-- ASCII digits `0`–`9`, accumulated from `acc` while the value stays within `limit`. -/
def digitsGo (limit : Nat) : Nat → List Nat → Option Nat
  | acc, [] => some acc
  | acc, d :: rest =>
    if 48 ≤ d ∧ d ≤ 57 ∧ acc * 10 + (d - 48) ≤ limit then digitsGo limit (acc * 10 + (d - 48)) rest
    else none

/-- The largest magnitude: `u32::MAX`, `i32::MAX`, or `2^31` after a `-`. -/
def limit (signed negative : Bool) : Nat :=
  if signed then (if negative then 2147483648 else 2147483647) else 4294967295

/-- The value of decimal text, or `none` where Rust's `parse` returns `Err`. -/
def parse (signed : Bool) : List Nat → Option Int
  | [] => none
  | x :: rest =>
    let negative := signed && x == 45
    let digits := if negative || x == 43 then rest else x :: rest
    if digits.isEmpty then none
    else Option.map (fun (v : Nat) => if negative then -(v : Int) else (v : Int)) (digitsGo (limit signed negative) 0 digits)

theorem digitsGo_none (l : Nat) : ∀ (acc : Nat) (ds : List Nat) (y : Nat), y ∈ ds → 128 ≤ y →
    digitsGo l acc ds = none
  | _, [], _, hy, _ => by simp at hy
  | acc, d :: rest, y, hy, hb => by
    simp only [digitsGo]
    split
    · rename_i h
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact digitsGo_none l _ rest y hy hb
    · rfl

/-- Any unit of 128 or more (part of a non-ASCII character) is an error. -/
theorem parse_none {signed : Bool} {xs : List Nat} {y : Nat} (hy : y ∈ xs) (hb : 128 ≤ y) :
    parse signed xs = none := by
  cases xs with
  | nil => simp at hy
  | cons x rest =>
    have hin : y ∈ (if (signed && x == 45) || x == 43 then rest else x :: rest) := by
      rcases List.mem_cons.mp hy with rfl | hy'
      · have h1 : (signed && y == 45) = false := by cases signed <;> simp; omega
        have h2 : (y == 43) = false := by simp; omega
        simp [h1, h2]
      · split <;> simp [hy']
    have hd := digitsGo_none (limit signed (signed && x == 45)) 0 _ y hin hb
    simp only [parse]
    rw [hd]
    split <;> simp

/-- A text encoding that writes an ASCII character as its code and gives
every other character some unit of 128 or more. -/
structure AsciiExact (enc : Char → List Nat) : Prop where
  ascii : ∀ c : Char, c.toNat < 128 → enc c = [c.toNat]
  other : ∀ c : Char, 128 ≤ c.toNat → ∃ y ∈ enc c, 128 ≤ y

theorem flatMap_ascii {enc : Char → List Nat} (he : AsciiExact enc) :
    ∀ cs : List Char, (∀ c ∈ cs, c.toNat < 128) → cs.flatMap enc = cs.map Char.toNat
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.flatMap_cons, List.map_cons]
    rw [he.ascii c (h c (by simp)), flatMap_ascii he cs (fun d hd => h d (by simp [hd]))]
    rfl

/-- Both encodings of a text parse alike: as its characters' codes. -/
theorem parse_encoded {enc : Char → List Nat} (he : AsciiExact enc) (signed : Bool) (cs : List Char) :
    parse signed (cs.flatMap enc) = parse signed (cs.map Char.toNat) := by
  by_cases hall : ∀ c ∈ cs, c.toNat < 128
  · rw [flatMap_ascii he cs hall]
  · simp only [Classical.not_forall, Nat.not_lt] at hall
    obtain ⟨c, hc, hb⟩ := hall
    obtain ⟨y, hy, hyb⟩ := he.other c hb
    rw [parse_none (List.mem_flatMap.mpr ⟨c, hc, hy⟩) hyb,
      parse_none (List.mem_map.mpr ⟨c, hc, rfl⟩) hb]

end TextParse
