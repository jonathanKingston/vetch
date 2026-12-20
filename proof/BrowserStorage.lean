import BrowserGuardsSound
import BrowserJson

/-!
TodoMVC's storage round trip: what `dom_write_json` saves, `dom_read_json`
reads back.

`dom_write_json` stores `JSON.stringify(value)` and `dom_read_json` returns
`{ value: JSON.parse(text) }` through the `optionalSnapshot` guard (both in
`BrowserBoundary.lean`). With `print` and `parse` from `BrowserJson.lean` as
the model of the two JSON functions, `snapshot_roundtrip` proves that every
snapshot Rust saves reads back as the same snapshot.

Trusted: that `print` and `parse` agree with V8's `JSON.stringify` and
`JSON.parse` where they claim an answer (checked by
`tools/browser_storage_diff.mjs`), and that `localStorage` returns the text it
was given.
-/

namespace BrowserBoundary.Storage

open BrowserBoundary

/-! ## Strings read back -/

theorem hex4_control : ∀ n : Fin 32,
    hex4 '0' '0' (hexDigit (n.val / 16)) (hexDigit (n.val % 16)) = some n.val := by
  decide

theorem escape_parse (c : Char) (rest : List Char) :
    parseStringBody (escapeChar c ++ rest) = consChar c (parseStringBody rest) := by
  by_cases h1 : c = '"'
  · subst h1; rw [show escapeChar '"' = ['\\', '"'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h2 : c = '\\'
  · subst h2; rw [show escapeChar '\\' = ['\\', '\\'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h3 : c = Char.ofNat 8
  · subst h3; rw [show escapeChar (Char.ofNat 8) = ['\\', 'b'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h4 : c = '\t'
  · subst h4; rw [show escapeChar '\t' = ['\\', 't'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h5 : c = '\n'
  · subst h5; rw [show escapeChar '\n' = ['\\', 'n'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h6 : c = Char.ofNat 12
  · subst h6; rw [show escapeChar (Char.ofNat 12) = ['\\', 'f'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h7 : c = '\r'
  · subst h7; rw [show escapeChar '\r' = ['\\', 'r'] from rfl, parseStringBody.eq_def]
    simp [unescape]
  by_cases h8 : c.toNat < 32
  · have hx := hex4_control ⟨c.toNat, h8⟩
    simp only at hx
    rw [show escapeChar c = ['\\', 'u', '0', '0', hexDigit (c.toNat / 16),
      hexDigit (c.toNat % 16)] by simp [escapeChar, h1, h2, h3, h4, h5, h6, h7, h8]]
    rw [parseStringBody.eq_def]
    simp [unescape, hx]
    omega
  · rw [show escapeChar c = [c] by simp [escapeChar, h1, h2, h3, h4, h5, h6, h7, h8]]
    rw [parseStringBody.eq_def]
    simp [h1, h2, h8]

theorem string_parse (cs rest : List Char) :
    parseStringBody (cs.flatMap escapeChar ++ '"' :: rest) = .ok (cs, rest) := by
  induction cs with
  | nil => rw [List.flatMap_nil, List.nil_append, parseStringBody.eq_def]; simp
  | cons c cs ih => rw [List.flatMap_cons, List.append_assoc, escape_parse, ih]; rfl

/-! ## Numbers read back -/

theorem digit_char : ∀ k : Fin 10,
    isDigit (Char.ofNat (48 + k.val)) = true ∧ (Char.ofNat (48 + k.val)).toNat = 48 + k.val := by
  decide

theorem digits_lt (n : Nat) (h : n < 10) : digits n = [Char.ofNat (48 + n)] := by
  rw [digits]; simp [h]

theorem digits_ge (n : Nat) (h : ¬n < 10) :
    digits n = digits (n / 10) ++ [Char.ofNat (48 + n % 10)] := by
  rw [digits]; simp [h]

theorem digits_isDigit (n : Nat) : ∀ c ∈ digits n, isDigit c = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [digits_lt n h]; simp [(digit_char ⟨n, h⟩).1]
    · rw [digits_ge n h]
      intro c hc
      simp only [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact ih (n / 10) (by omega) c hc
      · exact (digit_char ⟨n % 10, by omega⟩).1

theorem digitsValue_digits (n : Nat) : digitsValue (digits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · rw [digits_lt n h]; simp [digitsValue, (digit_char ⟨n, h⟩).2]
    · rw [digits_ge n h]
      have := ih (n / 10) (by omega)
      simp only [digitsValue, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
      have hc : (Char.ofNat (48 + n % 10)).toNat = 48 + n % 10 := (digit_char ⟨n % 10, by omega⟩).2
      rw [this, hc]
      omega

/-- The first digit is `0` only for zero itself. -/
theorem digits_head (n : Nat) :
    ∃ d more, digits n = d :: more ∧ (d = '0' → n = 0 ∧ more = []) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 10
    · refine ⟨_, [], digits_lt n h, fun hd => ⟨?_, rfl⟩⟩
      have := (digit_char ⟨n, h⟩).2
      rw [hd] at this
      simp at this
      omega
    · obtain ⟨d, more, hd, hz⟩ := ih (n / 10) (by omega)
      refine ⟨d, more ++ [Char.ofNat (48 + n % 10)], by rw [digits_ge n h, hd]; rfl, fun h0 => ?_⟩
      have := (hz h0).1
      omega

/-- What may follow a printed value: the end, or a separator. -/
def Delim : List Char → Prop
  | [] => True
  | c :: _ => c = ',' ∨ c = ']' ∨ c = '}'

theorem spanDigits_digits (ds rest : List Char) (hd : ∀ c ∈ ds, isDigit c = true)
    (hr : Delim rest) : spanDigits (ds ++ rest) = (ds, rest) := by
  induction ds with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c rest =>
      simp only [Delim] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
  | cons c ds ih =>
    simp only [List.cons_append, spanDigits, hd c (by simp), ↓reduceIte]
    rw [ih (fun c h => hd c (by simp [h]))]

theorem parseNumber_nat (n : Nat) (hn : n ≤ 2 ^ 53) (rest : List Char) (hr : Delim rest) :
    parseNumber (digits n ++ rest) = .ok (.num (.int n), rest) := by
  obtain ⟨d, more, hd, hz⟩ := digits_head n
  have hspan := spanDigits_digits (digits n) rest (digits_isDigit n) hr
  have hval := digitsValue_digits n
  rw [hd] at hspan hval
  have hd0 : d ≠ '-' := by
    intro h
    have := digits_isDigit n d (by rw [hd]; simp)
    rw [h] at this
    contradiction
  have hneg : splitSign (d :: more ++ rest) = (false, d :: more ++ rest) := by
    unfold splitSign
    split
    · rename_i h; simp at h; exact absurd h.1 hd0
    · rfl
  simp only [parseNumber, hd, List.cons_append] at hneg ⊢
  rw [hneg]
  simp only [← List.cons_append, hspan]
  have hlead : ¬(d = '0' ∧ more ≠ []) := fun ⟨h0, hm⟩ => hm (hz h0).2
  have hbig : ¬2 ^ 53 < n := by omega
  simp only [hlead, ↓reduceIte, hval, hbig]
  cases rest with
  | nil => rfl
  | cons c rest =>
    simp only [Delim] at hr
    rcases hr with rfl | rfl | rfl <;> rfl

/-! ## Values read back -/

/-- `t` is printed text that parses back to exactly `v`, given more fuel than its length,
    whatever separator follows. It starts with a character that is neither
    whitespace nor a closing bracket. -/
def Reads (v : JsVal) (t : List Char) : Prop :=
  (∃ c more, t = c :: more ∧ isWs c = false ∧ c ≠ ']' ∧ c ≠ '}') ∧
  ∀ fuel, t.length + 1 ≤ fuel → ∀ rest, Delim rest → parseValue fuel (t ++ rest) = .ok (v, rest)

theorem skipWs_cons (c : Char) (rest : List Char) (h : isWs c = false) :
    skipWs (c :: rest) = c :: rest := by
  simp [skipWs, h]

theorem parseValue_number (fuel : Nat) (c : Char) (rest : List Char) (hw : isWs c = false)
    (hc : c ≠ 'n' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ '"' ∧ c ≠ '[' ∧ c ≠ '{') :
    parseValue (fuel + 1) (c :: rest) = parseNumber (c :: rest) := by
  rw [parseValue, skipWs_cons c rest hw]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  split <;> simp_all

theorem reads_nat (n : Nat) (hn : n ≤ 2 ^ 53) : Reads (.num (.int n)) (digits n) := by
  obtain ⟨d, more, hd, -⟩ := digits_head n
  have hdig : isDigit d = true := digits_isDigit n d (by rw [hd]; simp)
  have hk : d.toNat - 48 < 10 ∧ 48 ≤ d.toNat := by
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig
    obtain ⟨h1, h2⟩ := hdig
    rw [Char.le_def, UInt32.le_iff_toNat_le] at h1 h2
    have : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := ⟨h1, h2⟩
    omega
  have hd' : d = Char.ofNat (48 + (d.toNat - 48)) := by
    rw [show 48 + (d.toNat - 48) = d.toNat by omega, Char.ofNat_toNat]
  refine ⟨⟨d, more, hd, ?_, ?_, ?_⟩, fun fuel hf rest hr => ?_⟩
  · rw [hd']; revert hk; generalize d.toNat - 48 = k; intro hk
    have : ∀ k : Fin 10, isWs (Char.ofNat (48 + k.val)) = false := by decide
    exact this ⟨k, hk.1⟩
  · rw [hd']; revert hk; generalize d.toNat - 48 = k; intro hk
    have : ∀ k : Fin 10, Char.ofNat (48 + k.val) ≠ ']' := by decide
    exact this ⟨k, hk.1⟩
  · rw [hd']; revert hk; generalize d.toNat - 48 = k; intro hk
    have : ∀ k : Fin 10, Char.ofNat (48 + k.val) ≠ '}' := by decide
    exact this ⟨k, hk.1⟩
  · obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    have hnot : ∀ k : Fin 10, isWs (Char.ofNat (48 + k.val)) = false ∧
        (Char.ofNat (48 + k.val) ≠ 'n' ∧ Char.ofNat (48 + k.val) ≠ 't' ∧
          Char.ofNat (48 + k.val) ≠ 'f' ∧ Char.ofNat (48 + k.val) ≠ '"' ∧
          Char.ofNat (48 + k.val) ≠ '[' ∧ Char.ofNat (48 + k.val) ≠ '{') := by decide
    have := hnot ⟨d.toNat - 48, hk.1⟩
    simp only at this
    rw [← hd'] at this
    rw [hd, List.cons_append, parseValue_number fuel d _ this.1 this.2, ← List.cons_append, ← hd,
      parseNumber_nat n hn rest hr]

theorem reads_str (s : String) : Reads (.str s) (printString s) := by
  refine ⟨⟨'"', _, rfl, by decide, by decide, by decide⟩, fun fuel hf rest hr => ?_⟩
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  simp only [printString, List.cons_append, List.append_assoc]
  rw [parseValue, skipWs_cons _ _ (by decide)]
  simp only [string_parse, String.ofList_toList, List.nil_append]

theorem reads_null : Reads .null ['n', 'u', 'l', 'l'] := by
  refine ⟨⟨'n', _, rfl, by decide, by decide, by decide⟩, fun fuel hf rest hr => ?_⟩
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  rw [parseValue]; rfl

theorem reads_bool (b : Bool) :
    Reads (.bool b) (if b then ['t', 'r', 'u', 'e'] else ['f', 'a', 'l', 's', 'e']) := by
  cases b
  · refine ⟨⟨'f', _, rfl, by decide, by decide, by decide⟩, fun fuel hf rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [parseValue]; rfl
  · refine ⟨⟨'t', _, rfl, by decide, by decide, by decide⟩, fun fuel hf rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [parseValue]; rfl

/-- Each value prints to text that reads back to it. -/
def AllRead (items : List JsVal) : Prop := ∀ v ∈ items, ∃ t, print v = some t ∧ Reads v t

theorem parseItems_reads (v : JsVal) (items : List JsVal) (h : AllRead (v :: items)) :
    ∃ body, printItems (v :: items) = some body ∧
      (∃ c more, body = c :: more ∧ isWs c = false ∧ c ≠ ']' ∧ c ≠ '}') ∧
      ∀ fuel, body.length + 2 ≤ fuel → ∀ acc rest, Delim rest →
        parseItems fuel acc (body ++ ']' :: rest) = .ok (.arr (acc ++ v :: items), rest) := by
  induction items generalizing v with
  | nil =>
    obtain ⟨t, ht, ⟨c, more, hc, hw, hb, hb'⟩, hp⟩ := h v (by simp)
    refine ⟨t, by simp [printItems, ht], ⟨c, more, hc, hw, hb, hb'⟩,
      fun fuel hf acc rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [parseItems, hp fuel (by omega) (']' :: rest) (by simp [Delim])]
    simp [skipWs, isWs]
  | cons w items ih =>
    obtain ⟨t, ht, ⟨c, more, hc, hw, hb, hb'⟩, hp⟩ := h v (by simp)
    obtain ⟨body, hbody, -, hp'⟩ := ih w (fun u hu => h u (by simp [hu]))
    refine ⟨t ++ ',' :: body, by simp [printItems, ht, hbody], ⟨c, more ++ ',' :: body,
      by simp [hc], hw, hb, hb'⟩, fun fuel hf acc rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    rw [parseItems, List.append_assoc, List.cons_append,
      hp fuel (by omega) (',' :: (body ++ ']' :: rest)) (by simp [Delim])]
    simp only [skipWs, isWs]
    simp only [show (',' = ' ' || ',' = '\t' || ',' = '\n' || ',' = '\r') = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [hp' fuel (by omega) (acc ++ [v]) rest hr]
    simp

theorem reads_arr (items : List JsVal) (h : AllRead items) :
    ∃ t, print (.arr items) = some t ∧ Reads (.arr items) t := by
  cases items with
  | nil =>
    refine ⟨['[', ']'], by simp [print, printItems], ⟨'[', _, rfl, by decide, by decide, by decide⟩,
      fun fuel hf rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [parseValue]; simp [skipWs, isWs]
  | cons v items =>
    obtain ⟨body, hbody, ⟨c, more, hc, hw, hb, hb'⟩, hp⟩ := parseItems_reads v items h
    refine ⟨'[' :: body ++ [']'], by simp [print, hbody], ⟨'[', _, rfl, by decide, by decide,
      by decide⟩, fun fuel hf rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have hp := hp fuel (by omega) [] rest hr
    rw [hc] at hp
    rw [parseValue, hc]
    simp only [skipWs, isWs, List.cons_append, List.append_assoc]
    simp only [show ('[' = ' ' || '[' = '\t' || '[' = '\n' || '[' = '\r') = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rw [List.nil_append, skipWs_cons c _ hw]
    split
    · rename_i h; simp at h; exact absurd h.1 hb
    · simpa using hp

/-! ## Objects read back -/

/-- Fields as `JSON.parse` makes them: every property enumerable. -/
def enumerable (fields : List (String × JsVal)) : List (String × Bool × JsVal) :=
  fields.map fun (k, v) => (k, true, v)

theorem setField_fresh (acc : List (String × Bool × JsVal)) (k : String) (v : JsVal)
    (h : ∀ e ∈ acc, e.1 ≠ k) : setField acc k v = acc ++ [(k, true, v)] := by
  induction acc with
  | nil => rfl
  | cons e acc ih =>
    obtain ⟨k', e', v'⟩ := e
    have hk : k' ≠ k := h (k', e', v') (by simp)
    simp [setField, hk, ih (fun e he => h e (by simp [he]))]

theorem parseFields_step (fuel : Nat) (acc : List (String × Bool × JsVal)) (k : String)
    (v : JsVal) (t : List Char) (sep : Char) (tail : List Char) (hsep : sep = ',' ∨ sep = '}')
    (hp : parseValue fuel (t ++ sep :: tail) = .ok (v, sep :: tail)) :
    parseFields (fuel + 1) acc ((printString k ++ ':' :: t) ++ sep :: tail) =
      if sep = ',' then parseFields fuel (setField acc k v) tail
      else .ok (.obj (setField acc k v), tail) := by
  rw [parseFields]
  simp only [printString, List.cons_append, List.append_assoc]
  rw [skipWs_cons '"' _ (by decide)]
  simp only [string_parse, List.nil_append]
  rw [skipWs_cons ':' _ (by decide)]
  simp only [hp, String.ofList_toList]
  rcases hsep with rfl | rfl
  · rw [skipWs_cons ',' _ (by decide)]; rfl
  · rw [skipWs_cons '}' _ (by decide)]; rfl

theorem parseFields_reads (k : String) (v : JsVal) (fields : List (String × JsVal))
    (hkeys : ((k, v) :: fields).map Prod.fst |>.Nodup)
    (h : AllRead (((k, v) :: fields).map Prod.snd)) :
    ∃ body, printFields (enumerable ((k, v) :: fields)) = some body ∧
      (∃ more, body = '"' :: more) ∧
      ∀ fuel, body.length + 2 ≤ fuel → ∀ acc rest, Delim rest →
        (∀ e ∈ acc, ∀ f ∈ (k, v) :: fields, e.1 ≠ f.1) →
        parseFields fuel acc (body ++ '}' :: rest) =
          .ok (.obj (acc ++ enumerable ((k, v) :: fields)), rest) := by
  induction fields generalizing k v with
  | nil =>
    obtain ⟨t, ht, -, hp⟩ := h v (by simp)
    refine ⟨printString k ++ ':' :: t, by simp [enumerable, printFields, ht], ⟨_, rfl⟩,
      fun fuel hf acc rest hr hacc => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    rw [parseFields_step fuel acc k v t '}' rest (by simp) (hp fuel (by omega) _ (by simp [Delim]))]
    simp only [show ('}' = ',') = False by decide, ↓reduceIte]
    rw [setField_fresh acc k v (fun e he => hacc e he (k, v) (by simp))]
    rfl
  | cons f fields ih =>
    obtain ⟨k₂, v₂⟩ := f
    obtain ⟨t, ht, -, hp⟩ := h v (by simp)
    have hkeys' : ((k₂, v₂) :: fields).map Prod.fst |>.Nodup := (List.nodup_cons.mp hkeys).2
    obtain ⟨body, hbody, ⟨more, hmore⟩, hp'⟩ :=
      ih k₂ v₂ hkeys' (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨printString k ++ ':' :: t ++ ',' :: body, ?_, ⟨_, rfl⟩,
      fun fuel hf acc rest hr hacc => ?_⟩
    · rw [show enumerable ((k, v) :: (k₂, v₂) :: fields) =
          (k, true, v) :: enumerable ((k₂, v₂) :: fields) from rfl, printFields, hbody]
      simp [ht, hmore]
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons] at hf
    rw [List.append_assoc, List.cons_append]
    rw [parseFields_step fuel acc k v t ',' (body ++ '}' :: rest) (by simp)
      (hp fuel (by omega) _ (by simp [Delim]))]
    simp only [↓reduceIte]
    have hfresh : ∀ e ∈ acc, e.1 ≠ k := fun e he => hacc e he (k, v) (by simp)
    rw [setField_fresh acc k v hfresh]
    have hk : k ∉ ((k₂, v₂) :: fields).map Prod.fst := (List.nodup_cons.mp hkeys).1
    rw [hp' fuel (by omega) _ rest hr (fun e he f hf => ?_)]
    · simp [enumerable]
    · simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hacc e he f (List.mem_cons_of_mem _ hf)
      · intro heq
        apply hk
        simp only at heq
        rw [heq]
        exact List.mem_map_of_mem hf

theorem reads_obj (fields : List (String × JsVal)) (hkeys : (fields.map Prod.fst).Nodup)
    (h : AllRead (fields.map Prod.snd)) :
    ∃ t, print (.obj (enumerable fields)) = some t ∧ Reads (.obj (enumerable fields)) t := by
  cases fields with
  | nil =>
    refine ⟨['{', '}'], by simp [print, printFields, enumerable],
      ⟨'{', _, rfl, by decide, by decide, by decide⟩, fun fuel hf rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    rw [parseValue]; simp [skipWs, isWs, enumerable]
  | cons f fields =>
    obtain ⟨k, v⟩ := f
    obtain ⟨body, hbody, ⟨more, hmore⟩, hp⟩ := parseFields_reads k v fields hkeys h
    refine ⟨'{' :: body ++ ['}'], by simp [print, hbody], ⟨'{', _, rfl, by decide, by decide,
      by decide⟩, fun fuel hf rest hr => ?_⟩
    obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hf
    have hp := hp fuel (by omega) [] rest hr (by simp)
    rw [hmore] at hp
    rw [parseValue, hmore]
    simp only [skipWs, isWs, List.cons_append, List.append_assoc]
    simp only [show ('{' = ' ' || '{' = '\t' || '{' = '\n' || '{' = '\r') = false by decide,
      Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [skipWs_cons '"' _ (by decide)]
    simpa using hp

/-! ## Snapshots -/

/-- The plain object a saved task is stored as. -/
def encodeTask (task : SavedTask) : JsVal :=
  .obj (enumerable [("id", .num (.int task.id.val)), ("completed", .bool task.completed),
    ("title", .str task.title)])

/-- The plain object a snapshot is stored as, fields in schema order. -/
def encodeSnapshot (s : Snapshot) : JsVal :=
  .obj (enumerable [("version", .num (.int s.version.val)), ("next_id", .num (.int s.nextId.val)),
    ("tasks", .arr (s.tasks.map encodeTask))])

theorem print_nat (n : Nat) (h : n ≤ 2 ^ 53) : print (.num (.int n)) = some (digits n) := by
  simp [print, h]

theorem reads_u32 (n : U32) :
    ∃ t, print (.num (.int n.val)) = some t ∧ Reads (.num (.int n.val)) t := by
  have h : n.val ≤ 2 ^ 53 := by have := n.isLt; omega
  exact ⟨_, print_nat n.val h, reads_nat n.val h⟩

theorem reads_task (task : SavedTask) : ∃ t, print (encodeTask task) = some t ∧ Reads (encodeTask task) t := by
  apply reads_obj _ (by simp)
  intro v hv
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact reads_u32 task.id
  · exact ⟨_, by cases task.completed <;> rfl, reads_bool task.completed⟩
  · exact ⟨_, rfl, reads_str task.title⟩

theorem reads_snapshot (s : Snapshot) :
    ∃ t, print (encodeSnapshot s) = some t ∧ Reads (encodeSnapshot s) t := by
  apply reads_obj _ (by simp)
  intro v hv
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact reads_u32 s.version
  · exact reads_u32 s.nextId
  · apply reads_arr
    intro v hv
    obtain ⟨task, -, rfl⟩ := List.mem_map.mp hv
    exact reads_task task

theorem decode_u32 (n : U32) : decodeU32 (JsVal.num (.int n.val)).denote = some n := by
  simp [JsVal.denote, decodeU32]

theorem decode_task (task : SavedTask) : decodeSavedTask (encodeTask task).denote = some task := by
  simp [encodeTask, enumerable, JsVal.denote, denoteFields, decodeSavedTask, List.lookup,
    decodeU32, decodeBool, decodeText]

theorem decode_tasks (tasks : List SavedTask) :
    (denoteItems (tasks.map encodeTask)).mapM decodeSavedTask = some tasks := by
  induction tasks with
  | nil => rfl
  | cons task tasks ih => simp [denoteItems, decode_task, ih]

theorem decode_snapshot (s : Snapshot) : decodeSnapshot (encodeSnapshot s).denote = some s := by
  simp [encodeSnapshot, enumerable, JsVal.denote, denoteFields, decodeSnapshot, List.lookup,
    decodeU32, decodeArray, decode_tasks]

/-- What Rust saves, Rust reads back: `JSON.stringify` of a stored snapshot
    parses back to the same value, and the `optionalSnapshot` guard that
    `dom_read_json`'s result passes through hands Rust `Some` of the same
    snapshot. -/
theorem snapshot_roundtrip (s : Snapshot) :
    ∃ text, print (encodeSnapshot s) = some text ∧ parse text = .ok (encodeSnapshot s) ∧
      ∃ out, Shape.guardRun .optionalSnapshot (.obj [("value", true, encodeSnapshot s)]) =
          some (.accept out) ∧
        decode .optionalSnapshot out.denote = some (some s) := by
  obtain ⟨text, hprint, -, hp⟩ := reads_snapshot s
  refine ⟨text, hprint, ?_, ?_⟩
  · have := hp (2 * text.length + 2) (by omega) [] trivial
    rw [List.append_nil] at this
    simp [parse, this, skipWs]
  · obtain ⟨out, hrun, hdec⟩ := optionalSnapshot_sound (.obj [("value", true, encodeSnapshot s)])
    refine ⟨out, hrun, ?_⟩
    rw [hdec]
    simp [JsVal.denote, denoteFields, decode, decodeBase, List.lookup, decode_snapshot]
    rfl

#print axioms snapshot_roundtrip

end BrowserBoundary.Storage
