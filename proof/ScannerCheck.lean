import AeneasJsCoreScalar
import ScannerValidation
import ScannerSpec

/-!
# What the scanner build must compute

The symbolic executor (`JsCore.Sym.symExport`) turns the scanner's JavaScript
into a loop tree. This file fixes that tree (`tree`) and proves, once, that it
runs the heading-marker state machine `ScannerJs.scanBytes`, so that it
implements the Aeneas model `MarkdownModel.scan` (through
`ScannerValidation.loop_rel`). A build then only needs a kernel check that the
executor computes this tree from its exact bytes (`Computes`); the theorems
below turn that check into statements about `callExport` on the shipped
module, with `symExport_sound` proved once for every module.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace ScannerCheck
open Aeneas Aeneas.Std JsCore JsCore.Scalar JsCore.Sym AeneasJsCoreScalar

/-- The compact LLBC byte tests, with the byte and the checked next offset in locals 3 and 4. -/
def dispatch : Tree :=
  .branch (.atom (.equal (.local 3) (.lit 10)))
    (.next [.lit 0, .local 1, .local 4])
    (.branch (.atom (.equal (.local 3) (.lit 35)))
      (.branch (.atom (.equal (.local 0) (.lit 0)))
        (.next [.lit 1, .local 1, .local 4])
        (.next [.lit 2, .local 1, .local 4]))
      (.branch (.atom (.not (.equal (.local 3) (.lit 32))))
        (.next [.lit 2, .local 1, .local 4])
        (.branch (.atom (.not (.equal (.local 0) (.lit 1))))
          (.next [.lit 2, .local 1, .local 4])
          (.bind .add (.local 1) (.lit 1) (.next [.lit 2, .local 5, .local 4])))))

/-- One iteration of the installed module's while-true loop. The index guard
and checked increment are both justified by the byte-slice length bound. -/
def body : Tree :=
  .branch (.atom (.boolean true))
    (.branch (.atom (.not (.less (.local 2) (.byteLen 0))))
      (.exit [.local 0, .local 1, .local 2])
      (.branch (.atom (.greaterEq (.local 2) (.lit 4294967295)))
        .panic
        (.let_ (.byteAt 0 (.local 2)) (.bind .add (.local 2) (.lit 1) dispatch))))
    (.exit [.local 0, .local 1, .local 2])

def after : Tree := .record [("phase", .local 0), ("headings", .local 1)]

/-- The tree every scanner build must compute: loop from `(phase, headings, 0)`. -/
def tree : Tree := .loop [.param 1, .param 2, .lit 0] body after

/-- The JavaScript export `fname` of module `path` computes the scanner tree. -/
abbrev Computes (prog : Program) (path : String) : Prop :=
  (symExport 1000 prog path "scan" [.bytes, .u32, .u32]).map Tree.canon = some tree.canon

def outcome : Option (Nat × Nat) → Outcome
  | some (p, h) => .record [("phase", .num p), ("headings", .num h)]
  | none => .panic

theorem ite_yes {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ite_no {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

theorem lit_eval (ps : Ctx) (l : List Value) (n : Nat) (h : n ≤ 4294967295) :
    evalE ps l (.lit n) = some (.num n) := by
  rw [evalE.eq_3, ite_yes (by unfold u32Max; omega)]

section
variable {ps : Ctx} {cs : List Nat} (hb : bytesOf ps 0 = some cs) (hlen : (cs.length : Int) ≤ u32Max)
  (hbyte : ∀ b ∈ cs, b ≤ 255)
include hb hlen hbyte

theorem body_step (p h o b : Nat) (hh : h ≤ u32Max) (ho : o < cs.length) (hcb : cs[o]? = some b) :
    evalT ps [.num p, .num h, .num o] body = match ScannerJs.step p h b with
      | some (p', h') => .next [.num p', .num h', .num (o + 1)]
      | none => .panic := by
  have hb255 : b ≤ 255 := hbyte b (List.mem_of_getElem? hcb)
  have hlo : (o : Int) < cs.length := by omega
  have hless : evalE ps [.num p, .num h, .num o] (.less (.local 2) (.byteLen 0)) = some (.bool true) := by
    rw [evalE.eq_5, evalE.eq_2, evalE.eq_13, hb]
    simp only [Option.bind_some, ite_yes hlen, compareNum, List.getElem?_cons_succ, List.getElem?_cons_zero,
      decide_eq_true hlo]
  have hat : evalE ps [.num p, .num h, .num o] (.byteAt 0 (.local 2)) = some (.num b) := by
    rw [evalE.eq_14, hb, evalE.eq_2]
    have c : (0 : Int) ≤ o ∧ b ≤ 255 := ⟨by omega, hb255⟩
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Int.toNat_natCast, hcb, ite_yes c]
  have hindex : evalE ps [.num p, .num h, .num o] (.greaterEq (.local 2) (.lit 4294967295)) =
      some (.bool false) := by
    rw [evalE.eq_8, evalE.eq_2, lit_eval ps _ _ (by decide)]
    have hi : ¬ (o : Int) ≥ ((4294967295 : Nat) : Int) := by unfold u32Max at hlen; omega
    simp only [compareNum, List.getElem?_cons_succ, List.getElem?_cons_zero, decide_eq_false hi]
  have hplus :
      checked .add (evalE ps ([.num p, .num h, .num o] ++ [.num b]) (.local 2))
        (evalE ps ([.num p, .num h, .num o] ++ [.num b]) (.lit 1)) =
      .ok (.num ((o + 1 : Nat) : Int)) := by
    rw [evalE.eq_2, lit_eval ps _ 1 (by decide)]
    have args : (0 : Int) ≤ o ∧ (o : Int) ≤ u32Max ∧ (0 : Int) ≤ ((1 : Nat) : Int) ∧
        ((1 : Nat) : Int) ≤ u32Max := by unfold u32Max at hlen ⊢; omega
    have sum : (0 : Int) ≤ (o : Int) + ((1 : Nat) : Int) ∧ (o : Int) + ((1 : Nat) : Int) ≤ u32Max := by
      unfold u32Max at hlen ⊢; omega
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      checked, Op.apply]
    rw [ite_yes args]
    simp only [sum.1, sum.2, and_self, ite_true]
    simp only [Nat.cast_add, Nat.cast_one]
  have L2 : ∀ (k : Nat) (hk : k ≤ 4294967295) (i : Nat) (v : Value),
      ([.num p, .num h, .num o] ++ [.num b] ++ [.num ((o + 1 : Nat) : Int)])[i]? = some v →
      evalE ps ([.num p, .num h, .num o] ++ [.num b] ++ [.num ((o + 1 : Nat) : Int)]) (.equal (.local i) (.lit k)) =
        equalValues true (some v) (some (.num k)) := by
    intro k hk i v hv
    rw [evalE.eq_9, evalE.eq_2, hv, lit_eval ps _ k hk]
  have e3 := fun k hk => L2 k hk 3 (.num b) rfl
  have e0 := fun k hk => L2 k hk 0 (.num p) rfl
  have nx : ∀ (k : Nat) (hk : k ≤ 4294967295),
      evalT ps ([.num p, .num h, .num o] ++ [.num b] ++ [.num ((o + 1 : Nat) : Int)]) (.next [.lit k, .local 1, .local 4]) =
        .next [.num k, .num h, .num ((o + 1 : Nat) : Int)] := by
    intro k hk
    rw [evalT.eq_7]
    simp only [evalAll, evalE.eq_2, lit_eval ps _ k hk, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.bind_some, Bind.bind, Pure.pure]
  simp only [body, evalT.eq_3, Cond.expr, evalE.eq_4, evalE.eq_11, hless, Bool.not_true, hindex, evalT.eq_10, hat]
  rw [evalT.eq_4, hplus]
  simp only [dispatch, evalT.eq_3, Cond.expr, evalE.eq_11]
  simp only [e3 10 (by decide), e3 35 (by decide), e3 32 (by decide), e0 0 (by decide), e0 1 (by decide),
    equalValues, nx 0 (by decide), nx 1 (by decide), nx 2 (by decide)]
  unfold ScannerJs.step
  by_cases b10 : b = 10
  · subst b10; simp only [eq_self_iff_true, decide_true, decide_false, true_and, and_true, false_and, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one]
  have n10 : decide ((b : Int) = ((10 : Nat) : Int)) = false := by simp only [decide_eq_false_iff_not]; omega
  by_cases b35 : b = 35
  · subst b35
    have n : decide (((35 : Nat) : Int) = ((10 : Nat) : Int)) = false := by decide
    have n' : ¬ (35 = 10) := by decide
    have n'' : ¬ (35 = 32) := by decide
    by_cases p0 : p = 0
    · subst p0; simp only [n, n', n'', eq_self_iff_true, decide_true, decide_false, true_and, and_true, false_and, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one]
    · have np : decide ((p : Int) = ((0 : Nat) : Int)) = false := by simp only [decide_eq_false_iff_not]; omega
      simp only [n, n', n'', np, p0, eq_self_iff_true, decide_true, decide_false, true_and, and_true, false_and, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one]
  have n35 : decide ((b : Int) = ((35 : Nat) : Int)) = false := by simp only [decide_eq_false_iff_not]; omega
  by_cases b32 : b = 32
  · subst b32
    have m10 : decide (((32 : Nat) : Int) = ((10 : Nat) : Int)) = false := by decide
    have m35 : decide (((32 : Nat) : Int) = ((35 : Nat) : Int)) = false := by decide
    have m' : ¬ (32 = 10) := by decide
    have m'' : ¬ (32 = 35) := by decide
    by_cases p1 : p = 1
    · subst p1
      have LJ : JsLoops.u32Max = 4294967295 := rfl
      have c1 : (0 : Int) ≤ (h : Int) ∧ (h : Int) ≤ u32Max ∧ (0 : Int) ≤ ((1 : Nat) : Int) ∧
          ((1 : Nat) : Int) ≤ u32Max := by unfold u32Max at hh ⊢; omega
      simp only [m10, m35, m', m'', LJ, Bool.not_true, eq_self_iff_true, decide_true, decide_false, true_and, and_true, false_and, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one]
      rw [evalT.eq_4, evalE.eq_2, lit_eval ps _ 1 (by decide)]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, checked,
        Op.apply]
      rw [ite_yes c1]
      by_cases room : h + 1 ≤ 4294967295
      · have c : (0 : Int) ≤ (h : Int) + ((1 : Nat) : Int) ∧ (h : Int) + ((1 : Nat) : Int) ≤ u32Max := by
          unfold u32Max; omega
        simp only [c.1, c.2, and_self, ite_true, room]
        rw [evalT.eq_7]
        simp only [evalAll, evalE.eq_2, lit_eval ps _ 2 (by decide), List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, Bind.bind, Pure.pure,
          Nat.cast_add, Nat.cast_one]
      · have c : ¬ ((h : Int) + ((1 : Nat) : Int) ≤ u32Max) := by
          unfold u32Max; omega
        simp only [c, and_false, ite_false, room]
    · have np : decide ((p : Int) = 1) = false := by simp only [decide_eq_false_iff_not]; omega
      simp only [m10, m35, m', m'', np, p1, Bool.not_true, Bool.not_false, eq_self_iff_true, decide_true, decide_false, true_and, and_true, false_and, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one]
  · have n32 : decide ((b : Int) = ((32 : Nat) : Int)) = false := by simp only [decide_eq_false_iff_not]; omega
    simp only [n10, n35, n32, b10, b35, b32, Bool.not_false, eq_self_iff_true, decide_true, decide_false, true_and, and_true, false_and, and_false, ite_true, ite_false, Nat.cast_add, Nat.cast_one]

omit hbyte in
theorem body_end (p h o : Nat) (ho : cs.length ≤ o) :
    evalT ps [.num p, .num h, .num o] body = .exit [.num p, .num h, .num o] := by
  have : ¬ ((o : Int) < cs.length) := by omega
  simp [body, evalT.eq_3, evalT.eq_10, evalT.eq_7, evalT.eq_8, evalT.eq_4, evalE, Cond.expr, compareNum, hb, hlen, this, evalAll]

theorem loop_spec : ∀ (n K p h o : Nat), o + n = cs.length → n < K → h ≤ u32Max →
    iterate (fun vs => evalT ps ([] ++ vs) body) (fun vs => evalT ps ([] ++ vs) after) K
      [.num p, .num h, .num o] = outcome (ScannerJs.scanBytes (cs.drop o) p h) := by
  intro n
  induction n with
  | zero =>
    intro K p h o len hK hh
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have drop : cs.drop o = [] := List.drop_of_length_le (by omega)
    simp only [iterate, List.nil_append, body_end hb hlen p h o (by omega), drop]
    simp [after, evalT.eq_9, evalFieldsE, evalE, outcome, ScannerJs.scanBytes]
  | succ n ih =>
    intro K p h o len hK hh
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have ho : o < cs.length := by omega
    have hcb : cs[o]? = some cs[o] := List.getElem?_eq_getElem ho
    have drop : cs.drop o = cs[o] :: cs.drop (o + 1) := List.drop_eq_getElem_cons ho
    simp only [iterate, List.nil_append, body_step hb hlen hbyte p h o cs[o] hh ho hcb, drop,
      ScannerJs.scanBytes]
    cases hs : ScannerJs.step p h cs[o] with
    | none => rfl
    | some r =>
      obtain ⟨p', h'⟩ := r
      simp only
      exact ih K p' h' (o + 1) (by omega) (by omega) (by
        have := ScannerJs.step_bound (h := h)
          (by unfold JsLoops.u32Max; unfold u32Max at hh; omega) hs
        unfold JsLoops.u32Max at this; unfold u32Max; omega)

end

/-- The tree, run with the scanner's arguments. -/
theorem tree_spec (bytes : List Nat) (p h fuel : Nat) (small : bytes.length ≤ u32Max)
    (hbyte : ∀ b ∈ bytes, b ≤ 255) (hp : p ≤ u32Max) (hh : h ≤ u32Max) (enough : bytes.length < fuel) :
    evalT ⟨[.ref 0, .num p, .num h], [.bytes bytes], fuel⟩ [] tree =
      outcome (ScannerJs.scanBytes bytes p h) := by
  have hb : bytesOf ⟨[.ref 0, .num p, .num h], [.bytes bytes], fuel⟩ 0 = some bytes := rfl
  have hlen : (bytes.length : Int) ≤ u32Max := by unfold u32Max at small ⊢; omega
  have hp' : (p : Int) ≤ u32Max := by unfold u32Max at hp ⊢; omega
  have hh' : (h : Int) ≤ u32Max := by unfold u32Max at hh ⊢; omega
  have := loop_spec hb hlen hbyte bytes.length fuel p h 0 (by omega) enough hh
  simp only [List.drop_zero] at this
  simp only [tree, evalT.eq_6, evalAll, evalE, List.getElem?_cons_succ, List.getElem?_cons_zero,
    show ((0 : Nat) : Int) ≤ u32Max by decide, ↓reduceIte, Bind.bind, Option.bind, Pure.pure]
  simpa using this

/-! ## Statements about the shipped module -/

/-- A call returns the record `{ phase, headings }`. -/
def Returns (prog : Program) (path : String) (bytes : List Nat) (p h : Nat) (p' h' : Nat) : Prop :=
  ∃ fuel heap a, callExport fuel prog path "scan" [.bytes bytes, .num p, .num h] = .ok (.ref a, heap) ∧
    heap[a]? = some (.record [("phase", .num p'), ("headings", .num h')])

def Throws (prog : Program) (path : String) (bytes : List Nat) (p h : Nat) : Prop :=
  ∃ fuel, callExport fuel prog path "scan" [.bytes bytes, .num p, .num h] = .error .thrown

/-- What a call does, as `scanBytes` says. -/
def Behaves (prog : Program) (path : String) (bytes : List Nat) (p h : Nat) : Option (Nat × Nat) → Prop
  | some (p', h') => Returns prog path bytes p h p' h'
  | none => Throws prog path bytes p h

theorem implements_spec {prog : Program} {path : String} (hc : Computes prog path)
    (bytes : List Nat) (p h : Nat) (small : bytes.length ≤ u32Max) (hbyte : ∀ b ∈ bytes, b ≤ 255)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    Behaves prog path bytes p h (ScannerJs.scanBytes bytes p h) := by
  obtain ⟨t, ht, he⟩ := computes hc
  have typed : allOk (allocateAll [] [.bytes bytes, .num p, .num h]).2
      (pad 3 (allocateAll [] [.bytes bytes, .num p, .num h]).1) [.bytes, .u32, .u32] = true := by
    simp [allocateAll, allocate, pad, allOk, okTy]
    unfold u32Max at small hp hh ⊢
    omega
  have hr := (symExport_sound ht [.bytes bytes, .num p, .num h]).1 typed (bytes.length + 1)
  have hv : (allocateAll [] [.bytes bytes, .num (p : Int), .num (h : Int)]) =
      ([.ref 0, .num p, .num h], [.bytes bytes]) := by simp [allocateAll, allocate]
  rw [hv] at hr
  simp only at hr
  rw [he, tree_spec bytes p h _ small hbyte hp hh (by omega)] at hr
  cases hs : ScannerJs.scanBytes bytes p h with
  | none => rw [hs] at hr; exact hr
  | some r =>
    obtain ⟨p', h'⟩ := r
    rw [hs] at hr
    exact hr

/-- Arguments of the wrong types (or out of range) are refused with a thrown error. -/
theorem rejects {prog : Program} {path : String} (hc : Computes prog path) (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 3 (allocateAll [] inputs).1) [.bytes, .u32, .u32] = false) :
    ∃ fuel, callExport fuel prog path "scan" inputs = .error .thrown :=
  rejects_of hc inputs bad

theorem bytesOf_le (chunk : Slice U8) : ∀ b ∈ ScannerValidation.bytesOf chunk, b ≤ 255 := by
  intro b hb
  simp only [ScannerValidation.bytesOf, List.mem_map] at hb
  obtain ⟨x, -, rfl⟩ := hb
  have := x.hBounds
  simp [U8.size] at this ⊢
  omega

/-- The model's result, as the JavaScript caller sees it. -/
def ModelRel (prog : Program) (path : String) (chunk : Slice U8) (p h : U32) (r : Result MarkdownModel.ScanState) :
    Prop :=
  (∀ s, r = .ok s →
    Returns prog path (ScannerValidation.bytesOf chunk) p.val h.val s.phase.val s.headings.val) ∧
  (r = .fail .integerOverflow → Throws prog path (ScannerValidation.bytesOf chunk) p.val h.val) ∧
  (r = .fail .integerOverflow ∨ ∃ s, r = .ok s)

/-- The shipped module implements the Aeneas model of `src/scanner.rs`. -/
theorem implements_model {prog : Program} {path : String} (hc : Computes prog path)
    (chunk : Slice U8) (p h : U32) (small : chunk.length ≤ U32.max) :
    ModelRel prog path chunk p h (MarkdownModel.scan chunk p h) := by
  have spec := implements_spec hc (ScannerValidation.bytesOf chunk) p.val h.val
    (by rw [ScannerValidation.bytesOf_length]; unfold u32Max; scalar_tac) (bytesOf_le chunk)
    (by unfold u32Max; scalar_tac) (by unfold u32Max; scalar_tac)
  have rel := ScannerValidation.loop_rel chunk small chunk.length p h 0#u32 (by simp)
  rw [show (0#u32 : U32).val = 0 from rfl, List.drop_zero] at rel
  revert spec rel
  cases ScannerJs.scanBytes (ScannerValidation.bytesOf chunk) p.val h.val with
  | none =>
    intro spec rel
    simp only [ScannerValidation.LoopRel] at rel
    have hs : MarkdownModel.scan chunk p h = .fail .integerOverflow := by
      simp [MarkdownModel.scan, rel]
    rw [hs]
    unfold ModelRel
    exact ⟨fun s e => by simp at e, fun _ => spec, Or.inl rfl⟩
  | some r =>
    obtain ⟨x, y⟩ := r
    intro spec rel
    obtain ⟨a, b, ha, hx, hy⟩ := rel
    have hs : MarkdownModel.scan chunk p h = .ok { phase := a, headings := b } := by
      simp [MarkdownModel.scan, ha]
    rw [hs]
    unfold ModelRel
    refine ⟨fun s e => ?_, fun e => by simp at e, Or.inr ⟨_, rfl⟩⟩
    have e' : s = { phase := a, headings := b } := by simp at e; exact e.symm
    subst e'
    rw [hx, hy]
    exact spec

/-- With a valid phase and room for one heading per byte, the shipped module
returns normally with a phase in `0..=2`. -/
theorem bounded {prog : Program} {path : String} (hc : Computes prog path)
    (chunk : Slice U8) (p h : U32) (small : chunk.length ≤ U32.max) (valid : p.val ≤ 2)
    (room : h.val + chunk.length ≤ U32.max) :
    ∃ p' h' : Nat, p' ≤ 2 ∧ Returns prog path (ScannerValidation.bytesOf chunk) p.val h.val p' h' := by
  have hb := scan_bounded chunk p h valid room
  obtain ⟨hok, -, hcases⟩ := implements_model hc chunk p h small
  rcases hcases with e | ⟨s, e⟩
  · rw [e] at hb; exact absurd hb (by simp [WP.spec_fail])
  · rw [e] at hb
    exact ⟨s.phase.val, s.headings.val, (WP.spec_ok s).mp hb, hok s e⟩

/-- Calls in sequence, each fed the state the previous one returned. -/
def Stream (prog : Program) (path : String) : List (List Nat) → Nat → Nat → Option (Nat × Nat) → Prop
  | [], p, h, r => r = some (p, h)
  | c :: cs, p, h, r =>
    (∃ p' h', Returns prog path c p h p' h' ∧ Stream prog path cs p' h' r) ∨
    (Throws prog path c p h ∧ r = none)

theorem stream_spec {prog : Program} {path : String} (hc : Computes prog path) :
    ∀ (cs : List (List Nat)) (p h : Nat), (∀ c ∈ cs, c.length ≤ u32Max ∧ ∀ b ∈ c, b ≤ 255) →
      p ≤ u32Max → h ≤ u32Max → Stream prog path cs p h (ScannerSpec.scanChunks cs p h)
  | [], p, h, _, _, _ => rfl
  | c :: cs, p, h, ok, hp, hh => by
    have hcall := implements_spec hc c p h (ok c (by simp)).1 (ok c (by simp)).2 hp hh
    simp only [ScannerSpec.scanChunks]
    cases hs : ScannerJs.scanBytes c p h with
    | none => rw [hs] at hcall; exact .inr ⟨hcall, rfl⟩
    | some r =>
      obtain ⟨p', h'⟩ := r
      rw [hs] at hcall
      have hhJ : h ≤ JsLoops.u32Max := by unfold JsLoops.u32Max; unfold u32Max at hh; omega
      have hcnt := ScannerSpec.scanBytes_count c p h hhJ
      rw [hs] at hcnt
      split at hcnt
      · rename_i hle
        simp only [Option.some.injEq, Prod.mk.injEq] at hcnt
        obtain ⟨rfl, rfl⟩ := hcnt
        have := ScannerSpec.endPhase_le p c
        have hp' : ((ScannerSpec.endPhase p c : Nat) : Int) ≤ u32Max := by unfold u32Max at hp ⊢; omega
        have hh' : ((h + ScannerSpec.markers true (ScannerSpec.context p ++ c) : Nat) : Int) ≤ u32Max := by
          unfold JsLoops.u32Max at hle; unfold u32Max; omega
        exact .inl ⟨_, _, hcall, stream_spec hc cs _ _ (fun c' m => ok c' (by simp [m])) hp' hh'⟩
      · cases hcnt

/-- From the initial state, calls in sequence count exactly the line-start `# `
markers of the whole stream, however it is chunked. -/
theorem stream_counts_markers {prog : Program} {path : String} (hc : Computes prog path)
    (cs : List (List Nat)) (ok : ∀ c ∈ cs, c.length ≤ u32Max ∧ ∀ b ∈ c, b ≤ 255) :
    Stream prog path cs 0 0 (if ScannerSpec.markers true cs.flatten ≤ u32Max then
      some (ScannerSpec.endPhase 0 cs.flatten, ScannerSpec.markers true cs.flatten) else none) := by
  have := stream_spec hc cs 0 0 ok (by decide) (by decide)
  rw [ScannerSpec.stream_count cs 0 (by decide)] at this
  have e : (ScannerSpec.markers true cs.flatten ≤ JsLoops.u32Max) =
      ((ScannerSpec.markers true cs.flatten : Int) ≤ u32Max) := by
    apply propext; unfold JsLoops.u32Max u32Max; omega
  simp only [Nat.zero_add, e] at this
  exact this

end ScannerCheck
