import BrowserBoundary

/-!
The printed DOM guards accept exactly what `decode` accepts.

`Shape.guardRun` runs the guard `dom-checked.mjs` uses for a shape, the one
`Shape.guardName` names, on a JavaScript value. `guard_sound` proves that for
every shape a call uses, other than storage reads, the guard returns the value
unchanged when `decode` accepts the `Wire` value it denotes, and throws a
`TypeError` otherwise. `optionalSnapshot_sound` proves that the storage guard
never throws, and returns a value that decodes to what the original decodes to.
-/

namespace BrowserBoundary

/-- What a guard should do with `v`, given what `decode` makes of it. -/
def verdict (decoded : Option α) (v : JsVal) : Outcome :=
  if decoded.isSome then .accept v else .reject

/-! ### Looking guards up -/

theorem lookup_u32 : guards.lookup "u32" = some u32Guard := rfl
theorem lookup_i32 : guards.lookup "i32" = some i32Guard := rfl
theorem lookup_f64 : guards.lookup "f64" = some f64Guard := rfl
theorem lookup_bool : guards.lookup "bool" = some boolGuard := rfl
theorem lookup_text : guards.lookup "text" = some textGuard := rfl
theorem lookup_unit : guards.lookup "unit" = some unitGuard := rfl
theorem lookup_eventCallback : guards.lookup "eventCallback" = some eventCallbackGuard := rfl
theorem lookup_timerCallback : guards.lookup "timerCallback" = some timerCallbackGuard := rfl
theorem lookup_fetchCallback : guards.lookup "fetchCallback" = some fetchCallbackGuard := rfl
theorem lookup_optionalText : guards.lookup "optionalText" = some optionalTextGuard := rfl
theorem lookup_functionHandle : guards.lookup "functionHandle" = some functionHandleGuard := rfl
theorem lookup_domError : guards.lookup "domError" = some domErrorGuard := rfl
theorem lookup_result : guards.lookup "result" = some resultGuard := rfl
theorem lookup_savedTask : guards.lookup "savedTask" = some savedTaskGuard := rfl
theorem lookup_snapshot : guards.lookup "snapshot" = some snapshotGuard := rfl
theorem lookup_optionalSnapshot :
    guards.lookup "optionalSnapshot" = some optionalSnapshotGuard := rfl

/-! ### Reading values -/

theorem lookup_denoteFields (fields : List (String × Bool × JsVal)) (key : String) :
    (denoteFields fields).lookup key = (fields.lookup key).map (·.2.denote) := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    obtain ⟨k, e, v⟩ := field
    simp only [denoteFields, List.lookup]
    split <;> simp_all

theorem get_obj (fields : List (String × Bool × JsVal)) (key : String) :
    (JsVal.obj fields).get key = (fields.lookup key).map (·.2) := rfl

/-! ### Running steps -/

theorem runSteps_nil (table param fuel v) :
    runSteps table param fuel [] v = some (.accept v) := by
  simp [runSteps]

theorem runSteps_check (table param fuel tests label rest v) :
    runSteps table param fuel (.check [] tests label :: rest) v =
      (evalAll tests v).bind fun ok => if ok then runSteps table param fuel rest v
        else some .reject := by
  simp only [runSteps, JsVal.getPath, Option.bind_eq_bind, Option.bind_some]

theorem runFn_steps (table param fuel name higher steps v) :
    runFn table param fuel ⟨name, higher, .steps steps⟩ v = runSteps table param fuel steps v := by
  simp [runFn]

/-- A guard that is one `checked(value, tests, label)`. -/
theorem runFn_single (table param fuel name tests label v) :
    runFn table param fuel (guardFn name [check tests label]) v =
      (evalAll tests v).map fun ok => if ok then .accept v else .reject := by
  simp only [guardFn, check, runFn_steps, runSteps_check, runSteps_nil]
  cases evalAll tests v with
  | none => rfl
  | some b => cases b <;> rfl

/-! ### Primitive guards -/

/-- `guard` behaves like `decoder` given at least `depth` fuel. -/
def Spec (guard : GuardFn) (decoder : Wire → Option α) (depth : Nat) : Prop :=
  ∀ param fuel v, depth ≤ fuel → runFn guards param fuel guard v = some (verdict (decoder v.denote) v)

theorem isSome_decodeI32_nat (v : Nat) :
    (decodeI32 (.nat v)).isSome = decide ((v : Int) < 2147483648) := by
  dsimp only [decodeI32]
  split
  · simp only [Option.isSome_some]; exact (decide_eq_true (by omega)).symm
  · simp only [Option.isSome_none]; exact (decide_eq_false (by omega)).symm

theorem isSome_decodeI32_negative (v : Nat) :
    (decodeI32 (.negative v)).isSome = decide (v ≤ 2147483648 ∧ 0 < v) := by
  dsimp only [decodeI32]
  split
  · simp only [Option.isSome_some]; exact (decide_eq_true (by omega)).symm
  · simp only [Option.isSome_none]; exact (decide_eq_false (by omega)).symm

theorem decodeI32_float (f) : decodeI32 (.float f) = none := rfl
theorem decodeI32_negZero : decodeI32 .negZero = none := rfl
theorem decodeI32_unit : decodeI32 .unit = none := rfl
theorem decodeI32_null : decodeI32 .null = none := rfl
theorem decodeI32_bool (b) : decodeI32 (.bool b) = none := rfl
theorem decodeI32_text (t) : decodeI32 (.text t) = none := rfl
theorem decodeI32_other : decodeI32 .other = none := rfl
theorem decodeI32_array (a) : decodeI32 (.array a) = none := rfl
theorem decodeI32_object (o) : decodeI32 (.object o) = none := rfl
theorem decodeI32_callable : decodeI32 .callable = none := rfl

/-- Decide a single-check guard on one kind of value. -/
macro "prim_simp" : tactic => `(tactic| (simp only [evalAll, Test.eval, verdict, JsVal.denote,
  decodeU32, isSome_decodeI32_nat, isSome_decodeI32_negative,
  decodeI32_float, decodeI32_negZero, decodeI32_unit, decodeI32_null, decodeI32_bool, decodeI32_text, decodeI32_other,
  decodeI32_array, decodeI32_object, decodeI32_callable, decodeF64, decodeBase, decodeBool, decodeText, Option.map_some, Option.bind_some,
  Option.pure_def, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ite_true,
  ite_false] <;> (try split) <;> (try split) <;> simp_all <;> (try omega) <;> (try rfl)))

/-- Case on a value, splitting numbers. -/
macro "prim_cases" v:ident : tactic => `(tactic| (cases $v:ident with
  | num n => cases n <;> prim_simp
  | _ => prim_simp))

theorem u32_spec : Spec u32Guard decodeU32 0 := by
  intro param fuel v _; simp only [u32Guard]; rw [runFn_single]; prim_cases v

theorem i32_spec : Spec i32Guard decodeI32 0 := by
  intro param fuel v _; simp only [i32Guard]; rw [runFn_single]
  cases v with
  | num n =>
    cases n with
    | int z =>
      simp only [evalAll, Test.eval, verdict, JsVal.denote, Option.pure_def]
      by_cases h0 : 0 ≤ z
      · by_cases h1 : z ≤ 2147483647
        · simp [h0, h1, isSome_decodeI32_nat]; omega
        · simp [h0, h1, isSome_decodeI32_nat]; omega
      · by_cases h1 : -2147483648 ≤ z
        · simp [h0, h1, isSome_decodeI32_negative]; omega
        · simp [h0, h1, isSome_decodeI32_negative]; omega
    | _ => prim_simp
  | _ => prim_simp

theorem f64_spec : Spec f64Guard decodeF64 0 := by
  intro param fuel v _; simp only [f64Guard]; rw [runFn_single]; prim_cases v

theorem bool_spec : Spec boolGuard decodeBool 0 := by
  intro param fuel v _; simp only [boolGuard]; rw [runFn_single]; prim_cases v

theorem text_spec : Spec textGuard decodeText 0 := by
  intro param fuel v _; simp only [textGuard]; rw [runFn_single]; prim_cases v

theorem unit_spec : Spec unitGuard (decodeBase .unit) 0 := by
  intro param fuel v _; simp only [unitGuard]; rw [runFn_single]; prim_cases v <;> rfl

theorem eventCallback_spec : Spec eventCallbackGuard (decodeBase .eventCallback) 0 := by
  intro param fuel v _; simp only [eventCallbackGuard]; rw [runFn_single]; prim_cases v <;> rfl

theorem timerCallback_spec : Spec timerCallbackGuard (decodeBase .timerCallback) 0 := by
  intro param fuel v _; simp only [timerCallbackGuard]; rw [runFn_single]; prim_cases v <;> rfl

theorem fetchCallback_spec : Spec fetchCallbackGuard (decodeBase .fetchCallback) 0 := by
  intro param fuel v _; simp only [fetchCallbackGuard]; rw [runFn_single]; prim_cases v <;> rfl

/-! ### Guards that call guards -/

theorem runSteps_call (table param fuel guard key rest v) :
    runSteps table param fuel (.call guard [key] :: rest) v =
      (v.get key).bind fun x => (runRef table param fuel guard x).bind fun
        | .reject => some .reject
        | .accept _ => runSteps table param fuel rest v := by
  simp only [runSteps, JsVal.getPath, Option.bind_eq_bind]
  cases v.get key with
  | none => rfl
  | some x => rfl

theorem runSteps_nullable (table param fuel rest v) :
    runSteps table param fuel (.nullable :: rest) v =
      match v with
      | .null => some (.accept .null)
      | _ => runSteps table param fuel rest v := by
  cases v <;> simp [runSteps]

theorem runRef_named (table param fuel name v) :
    runRef table param (fuel + 1) (.named name) v =
      (table.lookup name).bind fun g => runFn table none fuel g v := by
  simp [runRef]

theorem runRef_param (table param fuel v) :
    runRef table param (fuel + 1) .param v =
      param.bind fun g => runFn table none fuel g v := by
  simp [runRef]

/-- Call a guard that meets its spec. -/
theorem call_spec {g : GuardFn} {dec : Wire → Option α} {depth : Nat} (name : String)
    (hl : guards.lookup name = some g) (hs : Spec g dec depth) (param fuel key rest x fields)
    (hf : depth ≤ fuel) (hx : (JsVal.obj fields).get key = some x) :
    runSteps guards param (fuel + 1) (.call (.named name) [key] :: rest) (.obj fields) =
      if (dec x.denote).isSome then runSteps guards param (fuel + 1) rest (.obj fields)
      else some .reject := by
  rw [runSteps_call, hx]
  simp only [Option.bind_some, runRef_named, hl, hs _ _ _ hf, verdict]
  by_cases h : (dec x.denote).isSome <;> simp [h]

theorem optionalText_spec : Spec optionalTextGuard (decodeBase .optionalText) 1 := by
  intro param fuel v hf
  obtain ⟨fuel, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  simp only [optionalTextGuard, guardFn, check, runFn_steps, runSteps_nullable]
  cases v with
  | null => rfl
  | obj fields =>
    simp only [runSteps_check]
    match fields with
    | [] => rfl
    | [(k, e, x)] =>
      by_cases hk : k = "value"
      · subst hk
        rw [show evalAll [.isRecord ["value"], .keyCount 1] (.obj [("value", e, x)]) = some true
          from rfl]
        simp only [Option.bind_some, ↓reduceIte]
        rw [call_spec "text" lookup_text text_spec _ _ _ _ _ _ (Nat.zero_le _) rfl, runSteps_nil]
        simp only [verdict, JsVal.denote, denoteFields, decodeBase, ↓reduceIte]
        cases decodeText x.denote <;> rfl
      · have : evalAll [.isRecord ["value"], .keyCount 1] (.obj [(k, e, x)]) = some false := by
          have : ("value" == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
          simp [evalAll, Test.eval, List.lookup, this]
        rw [this]
        simp [verdict, JsVal.denote, denoteFields, decodeBase, hk]
    | _ :: _ :: _ =>
      simp [evalAll, Test.eval, verdict, JsVal.denote, denoteFields, decodeBase]
  | num n =>
    cases n <;> simp [runSteps_check, evalAll, Test.eval, verdict, JsVal.denote, decodeBase] <;>
      split <;> rfl
  | _ => simp [runSteps_check, evalAll, Test.eval, verdict, JsVal.denote, decodeBase]

/-- `outer` accepts exactly a one-field object `{ key: x }` whose `x` `inner` accepts. -/
def Wrapper (outer : Wire → Option β) (key : String) (inner : Wire → Option α) : Prop :=
  ∀ w, (outer w).isSome = match w with
    | .object [(k, x)] => k == key && (inner x).isSome
    | _ => false

theorem wrapper_spec {g : GuardFn} {inner : Wire → Option α} {outer : Wire → Option β} {depth}
    (n key name label) (hl : guards.lookup name = some g) (hs : Spec g inner depth)
    (hw : Wrapper outer key inner) :
    Spec (guardFn n [check [.isRecord [key], .keyCount 1] label, .call (.named name) [key]])
      outer (depth + 1) := by
  intro param fuel v hf
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  simp only [Wrapper] at hw
  simp only [guardFn, check, runFn_steps, runSteps_check, verdict]
  cases v with
  | obj fields =>
    match fields with
    | [] => simp [evalAll, Test.eval, JsVal.denote, denoteFields, hw]
    | [(k, e, x)] =>
      by_cases hk : k = key
      · subst hk
        have : evalAll [.isRecord [k], .keyCount 1] (.obj [(k, e, x)]) = some true := by
          simp [evalAll, Test.eval, List.lookup]
        rw [this]
        simp only [Option.bind_some, ↓reduceIte]
        rw [call_spec name hl hs _ _ _ _ x _ (by omega) (by simp [get_obj, List.lookup]),
          runSteps_nil]
        simp [JsVal.denote, denoteFields, hw]
        cases (inner x.denote).isSome <;> rfl
      · have hb : (key == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
        have hb' : (k == key) = false := beq_eq_false_iff_ne.mpr hk
        simp [evalAll, Test.eval, List.lookup, hb, JsVal.denote, denoteFields, hb', hw]
    | _ :: _ :: _ =>
      simp [evalAll, Test.eval, JsVal.denote, denoteFields, hw]
  | num n =>
    cases n with
    | int z => by_cases h : 0 ≤ z <;> simp [evalAll, Test.eval, JsVal.denote, hw, h]
    | _ => simp [evalAll, Test.eval, JsVal.denote, hw]
  | _ => simp [evalAll, Test.eval, JsVal.denote, hw]

theorem functionHandle_spec : Spec functionHandleGuard (decodeBase .functionHandle) 1 :=
  wrapper_spec _ _ _ _ lookup_u32 u32_spec <| by
    intro w
    match w with
    | .object [(k, x)] => simp [decodeBase]; by_cases hk : k = "raw" <;> simp [hk] <;> rfl
    | .object [] | .object (_ :: _ :: _) => rfl
    | .unit | .nat _ | .negative _ | .negZero | .float _ | .bool _ | .text _ | .null | .array _ | .callable
    | .other => rfl

theorem domError_spec : Spec domErrorGuard decodeDomError 1 :=
  wrapper_spec _ _ _ _ lookup_text text_spec <| by
    intro w
    match w with
    | .object [(k, x)] =>
      cases x <;> simp [decodeDomError, decodeText] <;> by_cases hk : k = "name" <;> simp [hk]
    | .object [] => rfl
    | .object (_ :: _ :: _) => simp [decodeDomError]
    | .unit | .nat _ | .negative _ | .negZero | .float _ | .bool _ | .text _ | .null | .array _ | .callable
    | .other => rfl

/-! ### Records -/

theorem savedTask_spec : Spec savedTaskGuard decodeSavedTask 1 := by
  intro param fuel v hf
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  simp only [savedTaskGuard, guardFn, check, runFn_steps, runSteps_check, verdict]
  cases v with
  | obj fields =>
    cases h1 : fields.lookup "id" <;> cases h2 : fields.lookup "completed" <;>
      cases h3 : fields.lookup "title" <;>
      simp [evalAll, Test.eval, h1, h2, h3, JsVal.denote, decodeSavedTask, lookup_denoteFields,
        call_spec "u32" lookup_u32 u32_spec, call_spec "bool" lookup_bool bool_spec,
        call_spec "text" lookup_text text_spec, get_obj, runSteps_nil]
    rename_i a b c
    cases decodeU32 a.2.denote <;> cases decodeBool b.2.denote <;> cases decodeText c.2.denote <;> rfl
  | num n =>
    cases n with
    | int z => by_cases h : 0 ≤ z <;> simp [evalAll, Test.eval, JsVal.denote, decodeSavedTask, h]
    | _ => simp [evalAll, Test.eval, JsVal.denote, decodeSavedTask]
  | _ => simp [evalAll, Test.eval, JsVal.denote, decodeSavedTask]

theorem runSteps_checkField (table param fuel key tests label rest v) :
    runSteps table param fuel (.check [key] tests label :: rest) v =
      (v.get key).bind fun x => (evalAll tests x).bind fun ok =>
        if ok then runSteps table param fuel rest v else some .reject := by
  simp only [runSteps, JsVal.getPath, Option.bind_eq_bind]
  cases v.get key with
  | none => rfl
  | some x => simp only [Option.bind_some]

theorem runSteps_each (table param fuel key guard rest v) :
    runSteps table param fuel (.each [key] guard :: rest) v =
      (v.get key).bind fun
        | .arr items => (runEach table param fuel guard items).bind fun ok =>
          if ok then runSteps table param fuel rest v else some .reject
        | _ => none := by
  simp only [runSteps, JsVal.getPath, Option.bind_eq_bind]
  cases v.get key with
  | none => rfl
  | some x =>
    simp only [Option.bind_some]
    cases x <;> try rfl
    rename_i items
    dsimp only
    cases runEach table param fuel guard items with
    | none => rfl
    | some b => cases b <;> rfl

theorem each_spec {g : GuardFn} {dec : Wire → Option α} {depth : Nat} (name : String)
    (hl : guards.lookup name = some g) (hs : Spec g dec depth) (param fuel)
    (hf : depth ≤ fuel) (items : List JsVal) :
    runEach guards param (fuel + 1) (.named name) items =
      some ((denoteItems items).mapM dec).isSome := by
  induction items with
  | nil => simp [runEach, denoteItems]
  | cons item rest ih =>
    rw [runEach, runRef_named, hl, Option.bind_some, hs _ _ _ hf]
    simp only [verdict, denoteItems, List.mapM_cons]
    cases h : dec item.denote with
    | none => simp
    | some a =>
      simp only [Option.isSome_some, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rw [ih]
      cases (denoteItems rest).mapM dec <;> rfl

theorem snapshot_spec : Spec snapshotGuard decodeSnapshot 2 := by
  intro param fuel v hf
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  simp only [snapshotGuard, guardFn, check, runFn_steps, runSteps_check, verdict]
  cases v with
  | obj fields =>
    cases h1 : fields.lookup "version" <;> cases h2 : fields.lookup "next_id" <;>
      cases h3 : fields.lookup "tasks" <;>
      simp [evalAll, Test.eval, h1, h2, h3, JsVal.denote, decodeSnapshot, lookup_denoteFields,
        call_spec "u32" lookup_u32 u32_spec, get_obj, runSteps_nil, runSteps_checkField,
        runSteps_each]
    rename_i a b c
    obtain ⟨_, t⟩ := c
    have he := each_spec "savedTask" lookup_savedTask savedTask_spec param fuel (by omega)
    cases t with
    | arr items =>
      simp only [Option.bind_some, ↓reduceIte, he, JsVal.denote, decodeArray]
      cases decodeU32 a.2.denote <;> cases decodeU32 b.2.denote <;> try rfl
      by_cases hm : ((denoteItems items).mapM decodeSavedTask).isSome
      · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hm
        simp [ht]
      · simp [Option.not_isSome_iff_eq_none.mp hm]
    | num n =>
      cases n with
      | int z =>
        by_cases h : 0 ≤ z <;> simp [JsVal.denote, decodeArray, h] <;>
          cases decodeU32 a.2.denote <;> cases decodeU32 b.2.denote <;> rfl
      | _ => simp [JsVal.denote, decodeArray] <;>
          cases decodeU32 a.2.denote <;> cases decodeU32 b.2.denote <;> rfl
    | _ =>
      simp [JsVal.denote, decodeArray] <;>
        cases decodeU32 a.2.denote <;> cases decodeU32 b.2.denote <;> rfl
  | num n =>
    cases n with
    | int z => by_cases h : 0 ≤ z <;> simp [evalAll, Test.eval, JsVal.denote, decodeSnapshot, h]
    | _ => simp [evalAll, Test.eval, JsVal.denote, decodeSnapshot]
  | _ => simp [evalAll, Test.eval, JsVal.denote, decodeSnapshot]

/-! ### Results -/

theorem runSteps_branch (table param fuel key yes other no rest v) :
    runSteps table param fuel (.branch key yes other no :: rest) v =
      (Test.eval (.anyKey [key]) v).bind fun b =>
        (v.get (if b then key else other)).bind fun x =>
          (runRef table param fuel (if b then yes else no) x).bind fun
            | .reject => some .reject
            | .accept _ => runSteps table param fuel rest v := by
  simp only [runSteps, Option.bind_eq_bind]
  cases Test.eval (.anyKey [key]) v with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    cases v.get (if b then key else other) with
    | none => rfl
    | some x => rfl

theorem result_spec {okG : GuardFn} {ok : Shape} {depth : Nat}
    (hs : Spec okG (decodeBase ok) depth) (fuel : Nat) (v : JsVal)
    (hf : depth + 1 ≤ fuel) (hf2 : 2 ≤ fuel) :
    runFn guards (some okG) fuel resultGuard v = some (verdict (decode (.result ok) v.denote) v) := by
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  simp only [resultGuard, check, runFn_steps, runSteps_check, verdict]
  cases v with
  | obj fields =>
    match fields with
    | [] => simp [evalAll, Test.eval, JsVal.denote, denoteFields, decode]
    | [(k, e, x)] =>
      by_cases hok : k = "ok"
      · subst hok
        simp [evalAll, Test.eval, List.lookup, runSteps_branch, get_obj, runRef_param,
          hs _ _ _ (show depth ≤ fuel by omega), verdict, runSteps_nil, JsVal.denote, denoteFields,
          decode]
        cases (decodeBase ok x.denote) <;> rfl
      · by_cases herr : k = "err"
        · subst herr
          simp [evalAll, Test.eval, List.lookup, runSteps_branch, get_obj, runRef_named,
            lookup_domError, domError_spec _ _ _ (show 1 ≤ fuel by omega), verdict, runSteps_nil,
            JsVal.denote, denoteFields, decode]
          cases (decodeDomError x.denote) <;> rfl
        · have h1 : ("ok" == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hok)
          have h2 : ("err" == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm herr)
          simp [evalAll, Test.eval, List.lookup, h1, h2, JsVal.denote, denoteFields, decode, hok,
            herr]
    | _ :: _ :: _ => simp [evalAll, Test.eval, JsVal.denote, denoteFields, decode]
  | num n =>
    cases n with
    | int z => by_cases h : 0 ≤ z <;> simp [evalAll, Test.eval, JsVal.denote, decode, h]
    | _ => simp [evalAll, Test.eval, JsVal.denote, decode]
  | _ => simp [evalAll, Test.eval, JsVal.denote, decode]

/-! ### Storage reads -/

theorem runFn_recover (table param fuel name higher key inner v) :
    runFn table param fuel ⟨name, higher, .recover key inner⟩ v =
      match v with
      | .null => some (.accept .null)
      | _ => match Test.eval (.isRecord [key]) v with
        | some true => (v.get key).bind fun item =>
          (runRef table param fuel inner item).bind fun
            | .reject => some (.accept .null)
            | .accept out => some (.accept (.obj [("value", true, out)]))
        | _ => some (.accept .null) := by
  rw [runFn]
  rfl

theorem optionalSnapshot_spec (param fuel v) (hf : 3 ≤ fuel) :
    ∃ out, runFn guards param fuel optionalSnapshotGuard v = some (.accept out) ∧
      decode .optionalSnapshot out.denote = decode .optionalSnapshot v.denote := by
  obtain ⟨fuel, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by omega⟩
  cases v with
  | null => exact ⟨.null, by simp [optionalSnapshotGuard, runFn], rfl⟩
  | obj fields =>
    cases h : fields.lookup "value" with
    | none =>
      refine ⟨.null, ?_, ?_⟩
      · simp [optionalSnapshotGuard, runFn_recover, Test.eval, h]
      · simp [JsVal.denote, decode, decodeBase, lookup_denoteFields, h]
    | some p =>
      obtain ⟨e, x⟩ := p
      have hs := snapshot_spec param fuel x (by omega)
      by_cases hx : (decodeSnapshot x.denote).isSome
      · refine ⟨.obj [("value", true, x)], ?_, ?_⟩
        · simp [optionalSnapshotGuard, runFn_recover, Test.eval, h, get_obj, runRef_named,
            lookup_snapshot, snapshot_spec _ _ _ (show 2 ≤ fuel by omega), verdict, hx]
        · simp [JsVal.denote, denoteFields, decode, decodeBase, lookup_denoteFields, h]
      · refine ⟨.null, ?_, ?_⟩
        · simp [optionalSnapshotGuard, runFn_recover, Test.eval, h, get_obj, runRef_named,
            lookup_snapshot, snapshot_spec _ _ _ (show 2 ≤ fuel by omega), verdict, hx]
        · simp [JsVal.denote, decode, decodeBase, lookup_denoteFields, h,
            Option.not_isSome_iff_eq_none.mp hx]
  | num n =>
    refine ⟨.null, ?_, ?_⟩
    · cases n <;> simp [optionalSnapshotGuard, runFn_recover, Test.eval]
    · cases n with
      | int z => by_cases hz : 0 ≤ z <;> simp [JsVal.denote, decode, decodeBase, hz]
      | _ => simp [JsVal.denote, decode, decodeBase]
  | _ =>
    refine ⟨.null, ?_, ?_⟩
    · simp [optionalSnapshotGuard, runFn_recover, Test.eval]
    · simp [JsVal.denote, decode, decodeBase]

/-! ### Every shape -/

/-- Shapes `guard_sound` covers: plain ones and results of plain ones. -/
def Shape.guarded : Shape → Bool
  | .result ok => ok.plain
  | s => s.plain

theorem guard_sound (s : Shape) (h : s.guarded) (v : JsVal) :
    s.guardRun v = some (verdict (decode s v.denote) v) := by
  cases s with
  | unit =>
    simp only [Shape.guardRun, Shape.guardName, lookup_unit]
    exact unit_spec _ _ _ (by decide)
  | u32 =>
    simp only [Shape.guardRun, Shape.guardName, lookup_u32]
    exact u32_spec _ _ _ (by decide)
  | i32 =>
    simp only [Shape.guardRun, Shape.guardName, lookup_i32]
    exact i32_spec _ _ _ (by decide)
  | f64 =>
    simp only [Shape.guardRun, Shape.guardName, lookup_f64]
    exact f64_spec _ _ _ (by decide)
  | bool =>
    simp only [Shape.guardRun, Shape.guardName, lookup_bool]
    exact bool_spec _ _ _ (by decide)
  | text =>
    simp only [Shape.guardRun, Shape.guardName, lookup_text]
    exact text_spec _ _ _ (by decide)
  | optionalText =>
    simp only [Shape.guardRun, Shape.guardName, lookup_optionalText]
    exact optionalText_spec _ _ _ (by decide)
  | snapshot =>
    simp only [Shape.guardRun, Shape.guardName, lookup_snapshot]
    exact snapshot_spec _ _ _ (by decide)
  | eventCallback =>
    simp only [Shape.guardRun, Shape.guardName, lookup_eventCallback]
    exact eventCallback_spec _ _ _ (by decide)
  | timerCallback =>
    simp only [Shape.guardRun, Shape.guardName, lookup_timerCallback]
    exact timerCallback_spec _ _ _ (by decide)
  | fetchCallback =>
    simp only [Shape.guardRun, Shape.guardName, lookup_fetchCallback]
    exact fetchCallback_spec _ _ _ (by decide)
  | functionHandle =>
    simp only [Shape.guardRun, Shape.guardName, lookup_functionHandle]
    exact functionHandle_spec _ _ _ (by decide)
  | optionalSnapshot => exact absurd h (by decide)
  | result ok =>
    simp only [Shape.guardRun, lookup_result]
    cases ok with
    | unit =>
      simp only [Shape.guardName, lookup_unit]
      exact result_spec unit_spec _ _ (by decide) (by decide)
    | u32 =>
      simp only [Shape.guardName, lookup_u32]
      exact result_spec u32_spec _ _ (by decide) (by decide)
    | i32 =>
      simp only [Shape.guardName, lookup_i32]
      exact result_spec i32_spec _ _ (by decide) (by decide)
    | f64 =>
      simp only [Shape.guardName, lookup_f64]
      exact result_spec f64_spec _ _ (by decide) (by decide)
    | bool =>
      simp only [Shape.guardName, lookup_bool]
      exact result_spec bool_spec _ _ (by decide) (by decide)
    | text =>
      simp only [Shape.guardName, lookup_text]
      exact result_spec text_spec _ _ (by decide) (by decide)
    | optionalText =>
      simp only [Shape.guardName, lookup_optionalText]
      exact result_spec optionalText_spec _ _ (by decide) (by decide)
    | snapshot =>
      simp only [Shape.guardName, lookup_snapshot]
      exact result_spec snapshot_spec _ _ (by decide) (by decide)
    | eventCallback =>
      simp only [Shape.guardName, lookup_eventCallback]
      exact result_spec eventCallback_spec _ _ (by decide) (by decide)
    | timerCallback =>
      simp only [Shape.guardName, lookup_timerCallback]
      exact result_spec timerCallback_spec _ _ (by decide) (by decide)
    | fetchCallback =>
      simp only [Shape.guardName, lookup_fetchCallback]
      exact result_spec fetchCallback_spec _ _ (by decide) (by decide)
    | functionHandle =>
      simp only [Shape.guardName, lookup_functionHandle]
      exact result_spec functionHandle_spec _ _ (by decide) (by decide)
    | optionalSnapshot | result _ => simp [Shape.guarded, Shape.plain] at h

theorem optionalSnapshot_sound (v : JsVal) :
    ∃ out, Shape.guardRun .optionalSnapshot v = some (.accept out) ∧
      decode .optionalSnapshot out.denote = decode .optionalSnapshot v.denote := by
  simp only [Shape.guardRun, Shape.guardName, lookup_optionalSnapshot]
  exact optionalSnapshot_spec _ _ _ (by decide)

/-- Every argument and result of every boundary call is covered by
    `guard_sound`, except storage reads, which `optionalSnapshot_sound` covers. -/
theorem calls_guarded : calls.all (fun call => call.args.all Shape.guarded &&
    (call.result.guarded || call.result matches .optionalSnapshot)) = true := by
  decide

#print axioms guard_sound
#print axioms optionalSnapshot_sound
#print axioms calls_guarded

end BrowserBoundary
