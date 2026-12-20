import AeneasScalar

namespace AeneasPrivateDecoders
open Aeneas.Std AeneasScalar

-- A valid None decodes successfully. An ill-typed Some fails the whole decode.
def decodeMaybe {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .optNone => some none
  | .optSome raw => Option.map some (decode raw)
  | _ => none

theorem decodeMaybe_roundtrip {α : Type} (encode : α → Value) (decode : Value → Option α)
    (roundtrip : ∀ item, decode (encode item) = some item) (item : Option α) :
    decodeMaybe decode (encodeOption encode item) = some item := by
  cases item <;> simp [encodeOption, decodeMaybe, roundtrip]

theorem decodeMaybe_sound {α : Type} (encode : α → Value) (decode : Value → Option α)
    (sound : ∀ value item, decode value = some item → encode item = value)
    (value : Value) (item : Option α) (decoded : decodeMaybe decode value = some item) :
    encodeOption encode item = value := by
  cases value <;> simp only [decodeMaybe] at decoded <;> try contradiction
  case optNone => cases decoded; rfl
  case optSome raw =>
    cases h : decode raw with
    | none => simp [h] at decoded
    | some x =>
      simp [h] at decoded
      subst item
      exact congrArg Value.optSome (sound raw x h)

theorem decodeMaybe_refuses {α : Type} (decode : Value → Option α)
    (raw : Value) (invalid : decode raw = none) :
    decodeMaybe decode (.optSome raw) = none := by
  simp [decodeMaybe, invalid]

#print axioms decodeMaybe_roundtrip
#print axioms decodeMaybe_sound
#print axioms decodeMaybe_refuses

def decodeUnit : Value → Option Unit
  | .unit x => some x
  | _ => none

theorem decodeUnit_roundtrip (x : Unit) : decodeUnit (.unit x) = some x := rfl

theorem decodeUnit_sound (v : Value) (x : Unit)
    (h : decodeUnit v = some x) : Value.unit x = v := by
  cases v <;> simp [decodeUnit] at h
  rfl

#print axioms decodeUnit_roundtrip
#print axioms decodeUnit_sound

def decodeWord : Value → Option U32
  | .uint x => some x
  | _ => none

def decodeSigned : Value → Option I32
  | .signed x => some x
  | _ => none

theorem decodeSigned_roundtrip (x : I32) : decodeSigned (.signed x) = some x := rfl

theorem decodeSigned_sound (v : Value) (x : I32)
    (h : decodeSigned v = some x) : Value.signed x = v := by
  cases v <;> simp [decodeSigned] at h
  subst x
  rfl

#print axioms decodeSigned_roundtrip
#print axioms decodeSigned_sound

-- Even a discriminant-only caller rejects invalid active payloads.
def decodeOwnedText : Value → Option String
  | .string x => some x
  | _ => none

theorem decodeOwnedText_roundtrip (x : Option String) :
    decodeMaybe decodeOwnedText (encodeOption Value.string x) = some x :=
  decodeMaybe_roundtrip Value.string decodeOwnedText (fun _ => rfl) x

theorem decodeOwnedText_sound (v : Value) (x : Option String)
    (h : decodeMaybe decodeOwnedText v = some x) : encodeOption Value.string x = v := by
  apply decodeMaybe_sound Value.string decodeOwnedText _ v x h
  intro raw item good
  cases raw <;> simp [decodeOwnedText] at good
  subst item
  rfl

#print axioms decodeOwnedText_roundtrip
#print axioms decodeOwnedText_sound

def decodeFlag : Value → Option Bool
  | .boolean x => some x
  | _ => none

theorem decodeOptionalSigned_roundtrip (x : Option I32) :
    decodeMaybe decodeSigned (encodeOption Value.signed x) = some x :=
  decodeMaybe_roundtrip Value.signed decodeSigned decodeSigned_roundtrip x

theorem decodeOptionalSigned_sound (v : Value) (x : Option I32)
    (h : decodeMaybe decodeSigned v = some x) : encodeOption Value.signed x = v :=
  decodeMaybe_sound Value.signed decodeSigned decodeSigned_sound v x h

#print axioms decodeOptionalSigned_roundtrip
#print axioms decodeOptionalSigned_sound

theorem decodeWord_roundtrip (x : Option U32) :
    decodeMaybe decodeWord (encodeOption Value.uint x) = some x :=
  decodeMaybe_roundtrip Value.uint decodeWord (fun _ => rfl) x

theorem decodeFlag_roundtrip (x : Option Bool) :
    decodeMaybe decodeFlag (encodeOption Value.boolean x) = some x :=
  decodeMaybe_roundtrip Value.boolean decodeFlag (fun _ => rfl) x

theorem decodeWord_sound (v : Value) (x : Option U32)
    (h : decodeMaybe decodeWord v = some x) : encodeOption Value.uint x = v := by
  apply decodeMaybe_sound Value.uint decodeWord _ v x h
  intro raw item good
  cases raw <;> simp [decodeWord] at good
  subst item
  rfl

theorem decodeFlag_sound (v : Value) (x : Option Bool)
    (h : decodeMaybe decodeFlag v = some x) : encodeOption Value.boolean x = v := by
  apply decodeMaybe_sound Value.boolean decodeFlag _ v x h
  intro raw item good
  cases raw <;> simp [decodeFlag] at good
  subst item
  rfl

#print axioms decodeWord_roundtrip
#print axioms decodeWord_sound
#print axioms decodeFlag_roundtrip
#print axioms decodeFlag_sound

-- The Result discriminant selects exactly one decoder. Malformed active
-- payloads and non-Result values have no decoding.
def decodeDataResult {α β : Type} (ok : Value → Option α) (err : Value → Option β) :
    Value → Option (core.result.Result α β)
  | .resOk raw => Option.map core.result.Result.Ok (ok raw)
  | .resErr raw => Option.map core.result.Result.Err (err raw)
  | _ => none

theorem decodeDataResult_roundtrip {α β : Type}
    (putOk : α → Value) (putErr : β → Value)
    (getOk : Value → Option α) (getErr : Value → Option β)
    (hOk : ∀ x, getOk (putOk x) = some x) (hErr : ∀ y, getErr (putErr y) = some y)
    (x : core.result.Result α β) :
    decodeDataResult getOk getErr (encodeResult putOk putErr x) = some x := by
  cases x <;> simp [decodeDataResult, encodeResult, hOk, hErr]

theorem decodeDataResult_sound {α β : Type}
    (putOk : α → Value) (putErr : β → Value)
    (getOk : Value → Option α) (getErr : Value → Option β)
    (hOk : ∀ v x, getOk v = some x → putOk x = v)
    (hErr : ∀ v y, getErr v = some y → putErr y = v)
    (v : Value) (x : core.result.Result α β)
    (h : decodeDataResult getOk getErr v = some x) : encodeResult putOk putErr x = v := by
  cases v <;> simp [decodeDataResult] at h
  · obtain ⟨a, ha, rfl⟩ := h
    simp [encodeResult, hOk _ _ ha]
  · obtain ⟨b, hb, rfl⟩ := h
    simp [encodeResult, hErr _ _ hb]

#print axioms decodeDataResult_roundtrip
#print axioms decodeDataResult_sound

def decodeVector {α : Type} (element : VectorElement) (decode : Value → Option α) :
    Value → Option (alloc.vec.Vec α)
  | .vector actual values =>
    if actual = element then do
      let decoded ← values.mapM decode
      if fits : decoded.length ≤ Usize.max then
        some (alloc.vec.Vec.from decoded fits)
      else none
    else none
  | _ => none

private theorem decodeItems_roundtrip {α : Type} (encode : α → Value) (decode : Value → Option α)
    (roundtrip : ∀ item, decode (encode item) = some item) (items : List α) :
    (items.map encode).mapM decode = some items := by
  induction items with
  | nil => rfl
  | cons item tail ih =>
    simp [List.mapM_cons, roundtrip, ih]

private theorem decodeItems_sound {α : Type} (encode : α → Value) (decode : Value → Option α)
    (sound : ∀ value item, decode value = some item → encode item = value)
    (values : List Value) (items : List α) (decoded : values.mapM decode = some items) :
    items.map encode = values := by
  induction values generalizing items with
  | nil =>
    simp at decoded
    subst items
    rfl
  | cons value tail ih =>
    rw [List.mapM_cons] at decoded
    cases current : decode value with
    | none => simp [current] at decoded
    | some item =>
      cases rest : tail.mapM decode with
      | none => simp [current, rest] at decoded
      | some items' =>
        simp [current, rest] at decoded
        subst items
        simp [sound value item current, ih items' rest]

theorem decodeVector_roundtrip {α : Type} (element : VectorElement)
    (encode : α → Value) (decode : Value → Option α)
    (roundtrip : ∀ item, decode (encode item) = some item) (vec : alloc.vec.Vec α) :
    decodeVector element decode (encodeVector element encode vec) = some vec := by
  simp only [encodeVector, decodeVector, ↓reduceIte, decodeItems_roundtrip encode decode roundtrip]
  have fits := vec.slice.property
  obtain ⟨slice⟩ := vec
  simp [alloc.vec.Vec.val, alloc.vec.Vec.from, fits, Slice.val_from]

theorem decodeVector_sound {α : Type} (element : VectorElement)
    (encode : α → Value) (decode : Value → Option α)
    (sound : ∀ value item, decode value = some item → encode item = value)
    (value : Value) (vec : alloc.vec.Vec α) (decoded : decodeVector element decode value = some vec) :
    encodeVector element encode vec = value := by
  cases value <;> try contradiction
  case vector actual values =>
    by_cases tag : actual = element
    · subst actual
      cases items : values.mapM decode with
      | none => simp [decodeVector, items] at decoded
      | some items' =>
        by_cases fits : items'.length ≤ Usize.max
        · simp [decodeVector, items, fits] at decoded
          subst vec
          simp [encodeVector, alloc.vec.Vec.from_val, decodeItems_sound encode decode sound values items' items]
        · simp [decodeVector, items, fits] at decoded
    · simp [decodeVector, tag] at decoded

theorem decodeVector_refuses_width {α : Type} (element : VectorElement) (decode : Value → Option α)
    (values : List Value) (items : List α) (decoded : values.mapM decode = some items)
    (overwide : Usize.max < items.length) :
    decodeVector element decode (.vector element values) = none := by
  simp [decodeVector, decoded, Nat.not_le_of_gt overwide]

#print axioms decodeVector_refuses_width
#print axioms decodeVector_roundtrip
#print axioms decodeVector_sound

def decodeOptionalRecord {α : Type} (id : Nat) (decode : Value → Option α) :
    Value → Option (Option α)
  | .optionalRecord actual payload =>
    if actual = id then
      match payload with
      | none => some none
      | some value => (decode value).map some
    else none
  | _ => none

theorem decodeOptionalRecord_roundtrip {α : Type} (id : Nat) (encode : α → Value)
    (decode : Value → Option α) (roundtrip : ∀ item, decode (encode item) = some item)
    (value : Option α) :
    decodeOptionalRecord id decode (encodeOptionalRecord id encode value) = some value := by
  cases value <;> simp [decodeOptionalRecord, encodeOptionalRecord, roundtrip]

theorem decodeOptionalRecord_sound {α : Type} (id : Nat) (encode : α → Value)
    (decode : Value → Option α) (sound : ∀ value item, decode value = some item → encode item = value)
    (value : Value) (item : Option α) (checked : decodeOptionalRecord id decode value = some item) :
    encodeOptionalRecord id encode item = value := by
  cases value <;> try contradiction
  case optionalRecord actual payload =>
    by_cases exactId : actual = id
    · subst actual
      cases payload with
      | none =>
        simp [decodeOptionalRecord] at checked
        subst item
        rfl
      | some payload =>
        cases itemValue : decode payload with
        | none => simp [decodeOptionalRecord, itemValue] at checked
        | some row =>
          simp [decodeOptionalRecord, itemValue] at checked
          subst item
          simp [encodeOptionalRecord, sound payload row itemValue]
    · simp [decodeOptionalRecord, exactId] at checked

#print axioms decodeOptionalRecord_roundtrip
#print axioms decodeOptionalRecord_sound

private def lookupEnum {α : Type} (tag : U32) : List (U32 × α) → Option α
  | [] => none
  | (key, value) :: rest => if tag = key then some value else lookupEnum tag rest

def decodeEnum {α : Type} (layout : Nat) (table : List (U32 × α)) : Value → Option α
  | .enumeration actual tag => if actual = layout then lookupEnum tag table else none
  | _ => none

private theorem lookupEnum_sound {α : Type} (tag : U32) (table : List (U32 × α))
    (item : α) (decoded : lookupEnum tag table = some item) :
    (tag, item) ∈ table := by
  induction table with
  | nil => simp [lookupEnum] at decoded
  | cons row rest ih =>
    rcases row with ⟨key, value⟩
    by_cases exactTag : tag = key
    · subst key
      simp [lookupEnum] at decoded
      subst item
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [lookupEnum, exactTag] using decoded))

theorem decodeEnum_sound {α : Type} (layout : Nat) (table : List (U32 × α)) (encode : α → Value)
    (observations : ∀ row ∈ table, encode row.2 = .enumeration layout row.1)
    (value : Value) (item : α) (decoded : decodeEnum layout table value = some item) :
    encode item = value := by
  cases value <;> try contradiction
  case enumeration actual tag =>
    by_cases exactLayout : actual = layout
    · subst actual
      exact observations (tag, item) (lookupEnum_sound tag table item (by simpa [decodeEnum] using decoded))
    · simp [decodeEnum, exactLayout] at decoded

#print axioms decodeEnum_sound

-- A constant subscript is kept as an exact bounded source value. Even
-- though the compact document reuses its u32 literal, the lookup and
-- comparison are still performed at the full usize width.
theorem castLiteralIndex (n : Nat) (h : n < 4294967296) :
    UScalar.cast .Usize (U32.ofNatCore n h) =
      Usize.ofNat n (Nat.le_of_lt_succ h) := by
  apply UScalar.eq_of_val_eq
  rw [U32.cast_Usize_val_eq, U32.ofNatCore_val_eq]
  exact (Usize.ofNatCore_val_eq (UScalar.bound_suffices .Usize n (Nat.le_of_lt_succ h))).symm

#print axioms castLiteralIndex
end AeneasPrivateDecoders
