import AeneasScalarTactics
import AeneasCalls
import AeneasVectorRemove
import AeneasNominal
import AeneasScalarMatcher
import Lean
import Lean.Meta.Match.MatcherApp.Basic
/- Untrusted elaborated-expression reification. A separate kernel invocation
checks source equivalence and exact interchange bytes before backend admission. -/
set_option Aeneas.customDoElab false
open Lean Lean.Meta AeneasScalar
-- The two comparisons choose different operands on ties. Exercise the
-- same wrapped result as the generated source proof for Ord::max.
open Aeneas Aeneas.Std in
example (a b : U32) :
    (if b.val ≤ a.val then Result.ok (Value.uint a) else Result.ok (Value.uint b)) =
      Result.ok (Value.uint (core.cmp.impls.OrdU32.max a b)) := by
  scalar_order_finish [core.cmp.impls.OrdU32.max]

private def head (e : Expr) (declName : Name) (arity : Nat) : Bool := e.isAppOfArity declName arity
/-- The library definitions behind `Ord::min`/`max`/`clamp` on u32. -/
private def ordNames : List Name :=
  [``Aeneas.Std.core.cmp.impls.OrdU32.min, ``Aeneas.Std.core.cmp.impls.OrdU32.max,
   ``Aeneas.Std.core.cmp.impls.OrdU32.clamp, ``Aeneas.Std.UScalar.clamp]

/-- A Rust scalar `const` item: Aeneas makes it a closed irreducible definition whose body is a
literal. The exporter reads it as that literal and the source proof unfolds it. -/
private def literalConst? (declName : Name) : MetaM (Option Expr) := do
  let some (.defnInfo info) := (← getEnv).find? declName | return none
  let v := info.value.consumeMData
  if info.levelParams.isEmpty && (head v ``Aeneas.Std.U64.ofNat 2 ||
      head v ``Aeneas.Std.U32.ofNat 2 || head v ``Aeneas.Std.U8.ofNat 2 ||
      v == mkConst ``Bool.true || v == mkConst ``Bool.false) then return some v
  return none
private structure RecordField where
  label : String
  projection : Name
  ty : Scalar
  deriving Inhabited
private structure RecordInfo where
  declName : Name
  ctor : Name
  fields : Array RecordField := #[]
  complete : Bool := false
  erased : Bool := false
  product : Bool := false
  -- A payload enum is lowered to a record: slot 0 is the variant index and
  -- each variant owns its own field slots. Empty for structures.
  variants : Array (Name × Array Nat) := #[]
  deriving Inhabited
private structure EnumInfo where
  declName : Name
  observer : Name
  constructors : Array (Name × Nat)
  deriving Inhabited
/-- An internal resolver slot is tied to three exact local declarations.
The slot never names a source constant or a public root. -/
private structure ClosedInstance where
  key : String
  functionName : Name
  carrier : Name
  dictionary : Name

private def ClosedInstance.source (s : ClosedInstance) : String :=
  "(@_root_." ++ s.functionName.toString ++ " _root_." ++ s.carrier.toString ++
    " _root_." ++ s.dictionary.toString ++ ")"

private def ClosedInstance.applyPrefix (s : ClosedInstance) (fn : Expr) : Expr :=
  mkApp2 fn (mkConst s.carrier) (mkConst s.dictionary)

private structure ExportState where
  instances : List ClosedInstance := []
  signedProduct : Option Nat := none
  records : Array RecordInfo := #[]
  enums : Array EnumInfo := #[]
  optionalRecords : List Nat := []
  payloadType : Option Name := none
  payloadBases : List Nat := []
  usesWordArray : Bool := false
  usesLiteralIndex : Bool := false
  usesByteEmpty : Bool := false
  /-- Generic source functions and trait instances inlined at closed type and
  instance arguments; their definitions join every source proof's simp set. -/
  inlined : List Name := []
  reassociated : Bool := false
  substitutedOk : Bool := false
private structure ExportContext where
  nominals : Array Name := #[]
  sourceTarget : Option AeneasSourceTarget.Header := none
  borrowedText : Bool := false
  vectorAppend : Bool := false
  privateOptionalU32 : Bool := false
  privateVectorLength : Bool := false
  privateEnumResult : Bool := false
  privateEnumMatch : Bool := false
  privateStrLiterals : Bool := false
  privateOptionalRecord : Bool := false
  privateOptionalU32Match : Bool := false
  privateVectorIndex : Bool := false
  privateNestedOptionalRecord : Bool := false
  signedFields : Bool := false
  liveIndex : Bool := false
  liveUpdate : Bool := false
  signedCasts : Bool := false
  optionValues : Bool := false
  optionalTextHost : Bool := false
  signedStores : Bool := false
  optionResults : Bool := false
  resultInputs : Bool := false
  textResults : Bool := false
  realReads : Bool := false
  frontRemove : Option Name := none
  signedRem : Bool := false
  wordBits : Bool := false
  checkedWords : Bool := false
  enumResults : Bool := false
  scalarResults : Bool := false
  payloadEnums : Bool := false
  sourceModule : Name := .anonymous
  inlineRecordCalls : Bool := false
  wordPayloads : Bool := false
  payloadReads : Bool := false
  payloadPairs : Bool := false
  payloadRecords : Bool := false
  nestedPayloads : Bool := false
  taggedResults : Bool := false
  closedInstances : Bool := false
  genericModule : Bool := false
  literalReplace : Bool := false
  /-- `to_string` of a single `u32` or `i32` parameter: the only use of `i32` it reads. -/
  decimalText : Bool := false
  /-- `BTreeMap<String, u32>` values and their `new`, `contains_key`, `len` and
  `insert`, once the generated source binds them to `AeneasTextMap`. -/
  textMaps : Bool := false
  formatText : Bool := false
  /-- `text.parse::<u32|i32>().unwrap_or(fallback)`. -/
  parseText : Bool := false
  /-- `vec![a, b, …]`, `vec![v; n]` and `vec![]` of `u32` returned. -/
  vecMacro : Bool := false
  /-- A `&mut String` parameter edited by `clear`, `push_str`, `push` and
  `+=`, once the generated source binds them to `AeneasMutString`. -/
  mutString : Bool := false
private abbrev ExportM := ReaderT ExportContext (StateT ExportState MetaM)
private def getRecords : ExportM (Array RecordInfo) := return (← get).records
private def modifyRecords (f : Array RecordInfo → Array RecordInfo) : ExportM Unit :=
  modify (fun state => {state with records := f state.records})
private def getEnums : ExportM (Array EnumInfo) := return (← get).enums
-- One ordered, optional record per variant. Lean retains constructor
-- names and field positions. The bound Charon layout supplies the public
-- labels for tuple and named fields, which have identical Lean types.
private partial def admitWordPayload (e : Expr) (declName : Name) (depth := 0) : ExportM Scalar := do
  let nested := (← read).nestedPayloads
  let prior ← getRecords
  if nested then
    if let some id := prior.findIdx? (·.declName == declName) then
      unless prior[id]!.complete && (← get).payloadBases.contains id do
        throwError "recursive or overlapping payload enum"
      return .record id
    unless depth ≤ 1 do throwError "expected a flat payload child"
  else if let some previous := (← get).payloadType then
    unless previous == declName do throwError "expected one nominal payload type"
    return .record 0
  let .inductInfo info ← getConstInfo declName | throwError "expected a local payload enum"
  unless (prior.isEmpty || nested) && info.numParams == 0 && info.numIndices == 0 &&
      info.levelParams.isEmpty && info.ctors.length ≥ 2 && info.ctors.length ≤ 32 do
    throwError "expected a monomorphic payload enum"
  -- Allocate each sum and its rows contiguously. A child may be shared
  -- by multiple arms. Incomplete reservations never count as a child.
  let base := prior.size
  unless base + 1 + info.ctors.length ≤ 256 do throwError "functional record budget exceeded"
  let blank := (⟨declName, declName, #[], false, false, false, #[]⟩ : RecordInfo)
  modifyRecords (· ++ Array.replicate (1 + info.ctors.length) blank)
  let mut arms : Array RecordInfo := #[]
  let mut slots := #[]
  for ctor in info.ctors do
    let .ctorInfo ci ← getConstInfo ctor | throwError "expected payload constructor"
    unless ci.induct == declName && ci.cidx == arms.size && ctor.getPrefix == declName &&
        ci.numParams == 0 && ci.numFields ≤ 16 do throwError "invalid payload constructor identity"
    let mut fields := #[]
    let mut ty := ci.type
    for i in [:ci.numFields] do
      let .forallE _ t rest .default := ty | throwError "invalid payload constructor binder"
      let field ← if t == mkConst ``Aeneas.Std.U32 then pure Scalar.u32
        else if t == mkConst ``Bool then pure Scalar.bool
        else if nested && depth == 0 then do
          let .const child [] := t | throwError "expected a local payload child"
          admitWordPayload t child 1
        else throwError "expected Boolean or u32 payload fields"
      fields := fields.push (⟨"_" ++ toString i, ctor, field⟩ : RecordField)
      ty := rest
    unless ty == e do throwError "invalid payload constructor result"
    slots := slots.push (⟨ctor.getString!, ctor, .option (.record (base + arms.size + 1))⟩ : RecordField)
    arms := arms.push ⟨ctor, ctor, fields, true, false, false, #[]⟩
  unless (nested && depth == 1) || arms.any (fun arm => !arm.fields.isEmpty) do
    throwError "expected a data-carrying enum"
  let outer : RecordInfo := ⟨declName, declName, slots, true, false, false, #[]⟩
  modify fun state => {state with
    records := prior ++ #[outer] ++ arms ++ state.records.extract (base + 1 + arms.size) state.records.size
    payloadBases := base :: state.payloadBases
    payloadType := some declName}
  return .record base

private def admitEnum (e : Expr) (declName : Name) : ExportM Scalar := do
  if let some id := (← getEnums).findIdx? (·.declName == declName) then return .enumeration id
  let .inductInfo info ← getConstInfo declName | throwError "expected fieldless enum"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      info.type == mkSort (.succ .zero) && !info.ctors.isEmpty && info.ctors.length ≤ 256 do throwError "unsupported functional enum shape"
  let u32 := mkConst ``Aeneas.Std.U32
  let instanceType := mkApp2 (mkConst ``Aeneas.Std.Discriminant [.zero,.zero]) e u32
  let instanceValue ← synthInstance? instanceType
  let some (.const observer []) := instanceValue.map Expr.consumeMData | throwError "functional enum requires a closed U32 discriminant observer"
  let mut constructors := #[]
  let mut seen : List Nat := []
  for ctor in info.ctors do
    let ctorInfo ← getConstInfoCtor ctor
    unless ctorInfo.induct == declName && ctorInfo.numParams == 0 && ctorInfo.numFields == 0 &&
        ctorInfo.levelParams.isEmpty do
      throwError "unsupported functional enum constructor"
    unless ← isDefEq ctorInfo.type e do throwError "functional enum constructor identity mismatch"
    let read := mkAppN (mkConst ``Aeneas.Std.Discriminant.read_discriminant [.zero,.zero])
      #[e,u32,mkConst observer,mkConst ctor]
    let value ← mkAppM ``Aeneas.Std.UScalar.val #[read]
    let reduced ← withTransparency .all (whnf value)
    let some tag ← getNatValue? reduced | throwError "functional enum observation did not reduce to a numeral"
    unless tag < 4294967296 && !seen.contains tag do throwError "duplicate or out-of-range functional enum observation"
    seen := tag :: seen
    constructors := constructors.push (ctor,tag)
  let enums ← getEnums
  unless enums.size < 256 do throwError "functional enum budget exceeded"
  unless enums.toList.foldl (fun n info => n + info.constructors.size) 0 + constructors.size ≤ 256 do
    throwError "functional enum observation budget exceeded"
  modify (fun state => {state with enums := state.enums.push ⟨declName,observer,constructors⟩})
  return .enumeration enums.size
private def elementScalar : VectorElement → Scalar
  | .words => .vector .u32 | .flags => .vector .bool
  | .i32 => .i32 | .f64 => .f64
  | .u32 => .u32 | .u8 => .u8 | .bool => .bool | .string => .string | .record id => .record id

private def optionalShape (records : Array RecordInfo) (nested : Bool) :
    Nat → Scalar → Except String OptionalField
  | 0, _ => .error "private optional record layout is too deep"
  | _+1, .u32 => .ok .u32
  | _+1, .u8 => .ok .u8
  | _+1, .bool => .ok .bool
  | _+1, .string => .ok .string
  | depth+1, .record id => do
    unless nested do throw "private optional record requires a flat scalar nominal record"
    let some record := records[id]? | throw "private optional record has an unknown layout"
    unless record.complete && !record.product && !record.erased do
      throw "private optional record requires a nominal nested layout"
    return .record id (← record.fields.toList.mapM (fun field => optionalShape records nested depth field.ty))
  | depth+1, .vector element => do
    unless nested do throw "private optional record requires a flat scalar nominal record"
    return .vector element (← optionalShape records nested depth (elementScalar element))
  | _+1, _ => .error "private optional record requires a flat scalar nominal record"

private def optionalShapes (records : Array RecordInfo) (nested : Bool) (id : Nat) :
    Except String (List OptionalField) := do
  let some record := records[id]? | throw "private optional record has an unknown layout"
  unless record.complete && !record.product && !record.erased do
    throw "private optional record requires a flat scalar nominal record"
  record.fields.toList.mapM fun field => optionalShape records nested 16 field.ty

private def checkedOptionalShapes (id : Nat) : ExportM (List OptionalField) := do
  match optionalShapes (← getRecords) (← read).privateNestedOptionalRecord id with
  | .ok shape => return shape
  | .error error => throwError error

-- Payload enum fields are restricted to closed primitive scalars, so the
-- record lowering needs no recursion and every slot has a literal default.
private def payloadFieldScalar (ty : Expr) : ExportM Scalar := do
  if ← isDefEq ty (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq ty (mkConst ``Aeneas.Std.U8) then return .u8
  if ← isDefEq ty (mkConst ``Bool) then return .bool
  throwError "payload enum fields must be u32, u8 or bool: {ty}"
private def admitPayloadEnum (declName : Name) (info : InductiveVal) (ctors : Array ConstructorVal) : ExportM Scalar := do
  let records ← getRecords
  if let some id := records.findIdx? (·.declName == declName) then
    unless records[id]!.complete && !records[id]!.variants.isEmpty do throwError "payload enum identity mismatch"
    return .record id
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty && !info.isRec &&
      info.type == mkSort (.succ .zero) && ctors.size ≤ 256 do
    throwError "unsupported payload enum shape"
  unless records.size < 256 do throwError "functional record budget exceeded"
  let mut fields : Array RecordField := #[⟨"tag", .anonymous, .u32⟩]
  let mut variants := #[]
  for ctor in ctors do
    unless ctor.numParams == 0 do throwError "unsupported parameterized payload enum constructor"
    let .str _ short := ctor.name | throwError "unsupported payload enum constructor name"
    unless !short.isEmpty && short.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !short.toList.head!.isDigit do
      throwError "unsupported payload enum constructor name"
    let mut ty := ctor.type
    let mut slots := #[]
    for index in [:ctor.numFields] do
      let .forallE _ domain body .default := ty | throwError "unsupported payload enum constructor field"
      unless !body.hasLooseBVars && !domain.hasLooseBVars do throwError "dependent payload enum field"
      slots := slots.push fields.size
      fields := fields.push ⟨short ++ "_" ++ toString index, .anonymous, ← payloadFieldScalar domain⟩
      ty := body
    unless ty == mkConst declName do throwError "payload enum constructor result mismatch"
    variants := variants.push (ctor.name, slots)
  modifyRecords (·.push ⟨declName, ctors[0]!.name, fields, true, false, false, variants⟩)
  return .record records.size
private def payloadSlotDefault : Scalar → ExportM ScalarExpr
  | .u32 => return .literal ⟨0, by decide⟩
  | .u8 => return .byteLiteral ⟨0, by decide⟩
  | .bool => return .boolean false
  | _ => throwError "payload enum slot has no default"
private partial def scalar (e : Expr) (fuel := 257) : ExportM Scalar := do
  if fuel == 0 then throwError "functional type depth exceeded"
  let e := e.consumeMData
  -- Registered identities must be checked before primitive equality or
  -- structural product normalization can erase their nominal metadata link.
  if let .const declName [] := e then
    if (← read).nominals.contains declName then
      let info ← getConstInfo declName
      unless info.levelParams.isEmpty && info.type == mkSort (.succ .zero) && info.value? == some (mkConst ``Unit) do
        throwError "nominal metadata does not describe a monomorphic Unit alias"
      let records ← getRecords
      if let some id := records.findIdx? (·.declName == declName) then return .record id
      unless records.size < 256 do throwError "functional record budget exceeded"
      modifyRecords (·.push ⟨declName, ``Unit.unit, #[], true, true, false, #[]⟩)
      return .record records.size
  if e == mkConst ``Unit then return .unit
  if (← read).textMaps then
    if let .const n _ := e.getAppFn then
      if n.toString.endsWith "alloc.collections.btree.map.BTreeMap" && e.getAppNumArgs == 3 then
        let a := e.getAppArgs
        unless (← isDefEq a[0]! (mkConst ``String)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
          throwError "only BTreeMap<String, u32> is modelled"
        unless ← isDefEq e (mkApp2 (mkConst ``AeneasTextMap.Map) (mkConst ``String) (mkConst ``Aeneas.Std.U32)) do
          throwError "BTreeMap is not bound to AeneasTextMap.Map"
        return .textMap
  -- A closure that captures nothing: Aeneas gives it a reducible alias of `Unit`.
  if let .const aliasName [] := e then
    -- Only a closure's state (`f.closure`, `f.closure_1`): an empty record erased to a
    -- `Unit` alias stays refused.
    let closureState := match aliasName with
      | .str _ last => last == "closure" || last.startsWith "closure_"
      | _ => false
    if closureState && (← isReducible aliasName) &&
        (← getConstInfo aliasName).value? == some (mkConst ``Unit) then return .unit
  let policy ← read
  if policy.realReads && e == mkConst ``UInt64 then return .f64
  if (policy.signedFields || policy.liveIndex || policy.liveUpdate || policy.signedRem || policy.signedCasts || policy.wordBits || policy.checkedWords || policy.optionValues || policy.signedStores || policy.resultInputs || policy.genericModule || policy.decimalText || policy.formatText || policy.parseText) && e == mkConst ``Aeneas.Std.I32 then
    return .i32
  -- Checked i32 operations bind the concrete IScalar instance result.
  if policy.wordBits && e == mkApp (mkConst ``Aeneas.Std.IScalar) (mkConst ``Aeneas.Std.IScalarTy.I32) then
    return .i32
  if ← isDefEq e (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq e (mkConst ``Aeneas.Std.U8) then return .u8
  if ← isDefEq e (mkConst ``Aeneas.Std.U64) then return .u64
  if ← isDefEq e (mkConst ``Bool) then return .bool
  if e == mkConst ``Aeneas.Std.Str && ((← read).borrowedText || (← read).formatText || (← read).parseText ||
      (← read).mutString) then return .str
  if ← isDefEq e (mkConst ``String) then return .string
  if ← isDefEq e (mkConst ``Aeneas.Std.Usize) then
    unless (← read).sourceTarget.isSome do
      throwError "unsupported or erased nominal functional type: {e}"
    return .usize
  if head e ``Aeneas.Std.Slice 1 then
    unless ← isDefEq e.getAppArgs[0]! (mkConst ``Aeneas.Std.U8) do
      throwError "unsupported byte slice element type"
    unless (← read).sourceTarget.isSome do throwError "byte slice requires source target provenance"
    return .bytes
  if head e ``Option 1 then
    let payloadType := e.getAppArgs[0]!
    if (← read).privateOptionalU32 && (← isDefEq payloadType (mkConst ``Aeneas.Std.U32)) then
      return .optionalU32
    if (← read).privateOptionalRecord then
      let .record id ← scalar payloadType (fuel-1)
        | throwError "private optional record requires a nominal record payload"
      let _ ← checkedOptionalShapes id
      modify (fun state => {state with optionalRecords := (state.optionalRecords ++ [id]).eraseDups})
      return .optionalRecord id
    let payload ← scalar payloadType (fuel-1)
    unless payload == .u32 || payload == .u8 || payload == .bool ||
        (policy.liveIndex && (payload == .vector .u32 || payload == .vector .bool)) ||
        (policy.checkedWords && payload == .i32) ||
        (policy.signedRem && payload == .i32) ||
        (policy.optionValues && (payload == .i32 || payload == .string)) ||
        (policy.optionalTextHost && (payload == .string || payload == .option .string)) do
      throwError "unsupported option payload type"
    return .option payload
  -- Read the error layout before the (possibly nominal) success type.
  -- Index zero belongs to the sole tagged sum in this profile.
  if policy.taggedResults && head e ``Aeneas.Std.core.result.Result 2 then
    let failure ← scalar e.getAppArgs[1]! (fuel-1)
    let success ← scalar e.getAppArgs[0]! (fuel-1)
    unless failure == .record 0 && (← get).payloadBases == [0] &&
        (success == .u32 || success == .unit || (success matches .record _)) do
      throwError "expected a tagged error with a word, unit or record success"
    return .result success failure
  if (policy.optionResults || policy.resultInputs || policy.textResults || policy.scalarResults) && head e ``Aeneas.Std.core.result.Result 2 then
    let success ← scalar e.getAppArgs[0]! (fuel-1)
    let failure ← scalar e.getAppArgs[1]! (fuel-1)
    if policy.textResults then
      unless success == .string && failure == .u32 do
        throwError "expected a Rust Result with owned text and a u32 error"
      return .result success failure
    -- Only the checked word residual may wrap a second scalar Result.
    -- The complete continuation shape is checked by nestedWordResult below.
    if policy.scalarResults && success == .result .u32 .bool && failure == .u32 then
      return .result success failure
    -- Only a checked From implementation can build a record error here.
    if policy.scalarResults && success == .u32 && failure == .record 0 then
      return .result success failure
    -- The explicit input and scalar result profiles also admit a unit success.
    if (policy.resultInputs || policy.scalarResults) && success == .unit && (failure == .u32 || failure == .bool) then
      return .result success failure
    unless [success, failure].all (fun ty =>
        ty == .u32 || ty == .bool || (policy.resultInputs && (ty == .i32 || (ty matches .record _)))) do
      throwError "expected scalar Rust Result arms"
    return .result success failure
  if (← read).privateEnumResult && head e ``Aeneas.Std.core.result.Result 2 then
    let args := e.getAppArgs
    unless args[1]! == mkConst ``Unit do throwError "private enum result requires a Unit error"
    let .enumeration id ← scalar args[0]! (fuel-1)
      | throwError "private enum result requires a checked fieldless enum success type"
    return .enumResult id
  -- Plain results carry integer or Boolean arms. Checked enum matches also admit TryFrom.
  if head e ``Aeneas.Std.core.result.Result 2 then
    let args := e.getAppArgs
    let ok ← scalar args[0]! (fuel-1)
    let err ← scalar args[1]! (fuel-1)
    unless [ok, err].all (fun p => p == .u32 || p == .u8 || p == .bool ||
        (policy.payloadEnums && (p == .unit || (p matches .enumeration _)))) do
      -- TryFrom is checked with --scalar-enum-match. A private enum result
      -- must still require its decoder outside the checked match profile.
      throwError "unsupported functional type: {e}"
    return .result ok err
  if head e ``Aeneas.Std.alloc.vec.Vec 1 then
    let element ← scalar e.getAppArgs[0]! (fuel-1)
    let element ← match element with
      | .u32 => pure VectorElement.u32 | .u8 => pure .u8
      | .i32 =>
        unless policy.liveIndex || policy.liveUpdate do throwError "unsupported functional vector element type"
        pure .i32
      | .f64 => pure .f64
      | .vector leaf =>
        unless policy.liveIndex && (leaf == .u32 || leaf == .bool) do
          throwError "unsupported functional vector element type"
        pure (if leaf == .u32 then .words else .flags)
      | .bool => pure .bool | .string => pure .string | .record id => pure (.record id)
      | _ => throwError "unsupported functional vector element type"
    return .vector element
  -- Products are structural intermediate values, distinct from nominal records.
  -- Intern their admitted component types into the same immutable aggregate IR.
  let product ← withTransparency .reducible (whnf e)
  if head product ``Prod 2 then
    let left ← scalar product.getAppArgs[0]! (fuel-1)
    let right ← scalar product.getAppArgs[1]! (fuel-1)
    if let .unit := left then throwError "unsupported unit product component"
    if let .unit := right then throwError "unsupported unit product component"
    let records ← getRecords
    if let some id := records.findIdx? (fun r => r.product && r.fields.size == 2 &&
        encodeScalar r.fields[0]!.ty == encodeScalar left &&
        encodeScalar r.fields[1]!.ty == encodeScalar right) then return .record id
    unless records.size < 256 do throwError "functional record budget exceeded"
    let env ← getEnv
    let mut next := records.size
    let mut label := ("_product" ++ toString next).toName
    while env.contains label || records.any (·.declName == label) do
      next := next+1
      label := ("_product" ++ toString next).toName
    modifyRecords (·.push ⟨label, ``Prod.mk,
      #[⟨"fst", ``Prod.fst, left⟩, ⟨"snd", ``Prod.snd, right⟩], true, false, true, #[]⟩)
    return .record records.size
  let .const declName [] := e | throwError "unsupported functional type: {e}"
  let env ← getEnv
  let some structureInfo := getStructureInfo? env declName | do
    if let .inductInfo info ← getConstInfo declName then
      if policy.wordPayloads then return ← admitWordPayload e declName
      if (← read).payloadEnums then
        let mut ctors := #[]
        for ctor in info.ctors do
          let .ctorInfo ctorInfo ← getConstInfo ctor | throwError "expected payload enum constructor"
          ctors := ctors.push ctorInfo
        if ctors.any (·.numFields > 0) then
          return ← admitPayloadEnum declName info ctors
      return ← admitEnum e declName
    throwError "unsupported or erased nominal functional type: {e}"
  let .inductInfo info ← getConstInfo declName | throwError "expected structure type"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      info.ctors.length == 1 && structureInfo.parentInfo.isEmpty do
    throwError "unsupported generic, inherited functional record: {e}"
  -- Keep the existing sum and positional rows at the same indices.
  -- Register the one nested enum before the enclosing product.
  if policy.payloadRecords && (← getRecords).isEmpty then
    for index in [:structureInfo.fieldNames.size] do
      let some projection := structureInfo.getProjFn? index | throwError "missing field projection"
      let .forallE _ domain ty .default := (← getConstInfo projection).type
        | throwError "invalid payload field signature"
      unless domain == e && !ty.hasLooseBVars do throwError "dependent payload field"
      if ty != mkConst ``Aeneas.Std.U32 && ty != mkConst ``Bool then
        let .const nestedName [] := ty | throwError "expected a nominal payload field"
        discard <| admitWordPayload ty nestedName
  let records ← getRecords
  if let some id := records.findIdx? (·.declName == declName) then
    unless records[id]!.complete do throwError "recursive functional record"
    return .record id
  unless records.size < 256 do throwError "functional record budget exceeded"
  let id := records.size
  modifyRecords (·.push ⟨declName, info.ctors.head!, #[], false, false, false, #[]⟩)
  let mut fields := #[]
  for index in [:structureInfo.fieldNames.size] do
    let some projection := structureInfo.getProjFn? index | throwError "missing field projection"
    let .forallE _ domain ty .default := (← getConstInfo projection).type
      | throwError "unsupported dependent functional field"
    unless domain == e && !ty.hasLooseBVars do throwError "dependent functional field"
    let label := structureInfo.fieldNames[index]!.getString!
    unless label != "__proto__" && !label.isEmpty && label.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !label.toList.head!.isDigit do
      throwError "unsupported functional field declName"
    let fieldType ← scalar ty (fuel-1)
    if let .unit := fieldType then throwError "unsupported unit functional field"
    fields := fields.push ⟨label, projection, fieldType⟩
  modifyRecords (fun records => records.set! id ⟨declName, info.ctors.head!, fields, true, false, false, #[]⟩)
  return .record id
private def isPlace : ScalarExpr → Bool
  | .unit | .record _ [] | .vectorEmpty _ | .enumLiteral .. | .optionalU32None | .enumResultErr _
  | .optionalRecordNone _
  | .param _ | .local _ | .strLiteral .. => true
  | .field _ _ base => isPlace base
  | .enumTag _ value => isPlace value
  | _ => false
-- Reconstruct only the types of already reified immutable operands. Unknown
-- places refuse; this is not a source-level type-preservation proof.
private def operandType (ctx : List (Option (ScalarExpr × Scalar))) (value : ScalarExpr) : ExportM Scalar := do
  match value with
  | .param index =>
    let some ty := ctx.findSome? (fun entry => match entry with
      | some (.param actual, ty) => if actual == index then some ty else none
      | _ => none) | throwError "missing parameter type fact"
    return ty
  | .local index =>
    let some ty := ctx.findSome? (fun entry => match entry with
      | some (.local actual, ty) => if actual == index then some ty else none
      | _ => none) | throwError "missing local type fact"
    return ty
  | .record id _ => return .record id
  | .vectorEmpty element => return .vector element
  | .enumLiteral id _ => return .enumeration id
  | .enumTag .. => return .u32
  | .optionalU32None | .optionalU32Some _ => return .optionalU32
  | .optionalRecordNone id | .optionalRecordSome id _ _ => return .optionalRecord id
  | .enumResultOk id _ | .enumResultErr id => return .enumResult id
  | .strLiteral .. => return .str
  | .field id index _ =>
    let some field := (← getRecords)[id]!.fields[index]? | throwError "unknown aggregate field"
    return field.ty
  | .unit => return .unit
  | .literal _ => return .u32
  | .checked _ x _ => return .option (← operandType ctx x)
  | .word _ x _ | .wrap _ x _ | .complement x => operandType ctx x
  | .signedLiteral .. => return .i32
  | .byteLiteral _ => return .u8
  | .longLiteral _ => return .u64
  | .longCmp .. => return .bool
  | .cast target _ => return target
  | .narrowLong target _ => return target
  | .byteSliceLength _ | .vectorLength _ _ => return .usize
  | .none payload => return .option payload
  | .some value => return .option (← operandType ctx value)
  | .resultOk err value => return .result (← operandType ctx value) err
  | .resultErr ok value => return .result ok (← operandType ctx value)
  | .boolean _ | .equal .. | .different .. | .less .. | .greater .. | .lessEqual .. | .greaterEqual .. | .not _ => return .bool

-- New text/vector types are value/codec groundwork, not an operation policy.
private def refuseCollectionComparison (ctx : List (Option (ScalarExpr × Scalar)))
    (left right : ScalarExpr) : ExportM Unit := do
  for value in [left, right] do
    match ← operandType ctx value with
    | .string | .str | .vector _ => throwError "functional string/vector operations require separate lowering"
    | .enumeration _ => throwError "functional enum operations require separate lowering"
    | .optionalU32 => throwError "functional optional u32 operations require separate lowering"
    | .option _ => throwError "functional option comparisons are unsupported"
    | .result .. => throwError "functional result comparisons are unsupported"
    | .optionalRecord _ => throwError "functional optional record comparisons are unsupported"
    | .enumResult _ => throwError "functional enum result operations require separate lowering"
    | _ => pure ()
-- Keep the signed matcher in the explicit word mode.
-- This checks only already reified operands, not general source preservation.
private def matcherScalar (discrType : Expr) : ExportM Scalar := do
  let ty ← scalar discrType
  match ty with
  | .u8 | .u32 => return ty
  | .i32 =>
    if (← read).wordBits then return ty
    throwError "expected u8/u32 matcher"
  | .optionalU32 =>
    if (← read).privateOptionalRecord then throwError "functional optional u32 matcher requires separate lowering"
    else throwError "expected u8/u32 matcher"
  | .enumeration _ =>
    if (← read).privateEnumResult then throwError "functional fieldless enum matcher requires separate lowering"
    else throwError "expected u8/u32 matcher"
  | _ => throwError "expected u8/u32 matcher"
private def checkMatcherSubject (ctx : List (Option (ScalarExpr × Scalar)))
    (subject : ScalarExpr) (ty : Scalar) : ExportM Unit := do
  AeneasScalarMatcher.requireSubject (← operandType ctx subject) ty

-- Eta expansion preserves the sequencing of bind. Tuple destructuring is then
-- normalized by the explicit, pure Aeneas uncurry rule below.
private def continuationLambda (alpha continuation : Expr) : Expr :=
  let continuation := continuation.consumeMData.headBeta
  if continuation.isLambda then continuation
  else .lam `_bound alpha
    (mkApp (continuation.liftLooseBVars 0 1) (.bvar 0)) .default
private def uncurryApplication (e : Expr) : Option Expr :=
  if head e ``Aeneas.Std.uncurry 5 then
    let args := e.getAppArgs
    some (mkApp2 args[3]! (mkProj ``Prod 0 args[4]!) (mkProj ``Prod 1 args[4]!)).headBeta
  else none

private def replacesText (callee : Name) : MetaM Bool := do
  let builtin := ``AeneasBorrowedText.replace
  if callee == builtin then return true
  return (← getConstInfo callee).value?.map Expr.consumeMData == some (mkConst builtin)

/-- The blanket `ToString::to_string`, linked to `AeneasDecimal.toString` in the
generated source. Its applications are read only after the exact link is checked. -/
private def decimalLink (callee : Name) : MetaM Bool := do
  unless callee.toString.endsWith "alloc.string.ToString.Blanket.to_string" do return false
  let .defnInfo _ ← getConstInfo callee | return false
  return true

/-- The generated `BTreeMap` operations and the `String`/`str` instances they
are called with, which the source proof unfolds to `AeneasTextMap`: a used
operation or instance, and the method an instance stores. -/
private def mapRules (used : Name) : MetaM (List Name) := do
  let text := used.toString
  let op := (text.splitOn "alloc.collections.btree.map.").length > 1
  let inst := text.endsWith ".Insts.CoreBorrowBorrowStr" || text.endsWith ".Insts.CoreCmpOrd" ||
    text.endsWith ".Insts.CoreAllocAllocatorClone"
  unless op || inst do return []
  let .defnInfo _ ← getConstInfo used | return []
  let env ← getEnv
  let methods := [used ++ `borrow, used ++ `cmp].filter env.contains
  return used :: methods
/-- The `format!` model the certifier links rustc's expansion to; the source
proof unfolds each one the body uses. -/
private def formatNames : List Name :=
  [``AeneasFormat.display, ``AeneasFormat.arguments, ``AeneasFormat.format, ``AeneasFormat.mustUse]

/-- What the source proof unfolds to meet `Tree.format`'s evaluation: the
argument texts and each `Render` instance. `AeneasFormat.run` stays folded
on both sides. -/
private def formatRules : List Name :=
  [``AeneasScalar.evalFormat, ``AeneasScalar.formatTexts, ``AeneasFormat.renderU32,
   ``AeneasFormat.renderI32, ``AeneasFormat.renderBool, ``AeneasFormat.renderStr, ``AeneasFormat.strText]

/-- A `format!` body: each argument displayed, the template applied, the
text returned. -/
private def formatShape : Tree → Bool
  | .bind .string (.text (.decimal _) (.param _)) rest
  | .bind .string (.text .boolText (.param _)) rest
  | .bind .string (.text .strText (.param _)) rest
  | .bind .string (.format _ _) rest
  | .bind .string (.ret (.local _)) rest => formatShape rest
  | .ret (.local _) => true
  | _ => false

/-- Source rules for `vec!`: the array literal and `from_elem` read as lists. -/
private def vecRules : List Name :=
  [``AeneasScalar.from_elem_u32, ``AeneasScalar.encodeVector_literal, ``AeneasScalar.encodeVector_new,
   ``Aeneas.Std.U32.cast_Usize_val_eq, ``AeneasScalar.evalVectorRepeat, ``Aeneas.Std.bind_assoc]

/-- A list literal `[a, b, …]`. -/
private partial def listLiteral? (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    (listLiteral? e.getAppArgs[2]!).map (e.getAppArgs[1]! :: ·)
  else none

/-- The `str::parse` model the certifier links; the source proof unfolds
`evalParseOr` to meet it. `fromStrU32`/`fromStrI32` and `unwrap_or` stay folded
on both sides. -/
private def parseNames : List Name :=
  [``AeneasParse.fromStrU32, ``AeneasParse.fromStrI32]
/-- The `String` edits the certifier links `&mut String` methods to. The source
proof unfolds `evalStringEdit` and keeps these folded on both sides. -/
private def mutStringNames : List Name :=
  [``AeneasMutString.clear, ``AeneasMutString.pushStr, ``AeneasMutString.push]

/-- Linked `String` functions the source proof unfolds outright. -/
private def mutStringRules : List Name :=
  [``AeneasMutString.clone, ``AeneasMutString.deref]

/-- Rules the source proof unfolds for a linked `to_string`. -/
private def decimalRules : List Name :=
  [``AeneasDecimal.toString, ``AeneasDecimal.renderU32, ``AeneasDecimal.renderI32]

private def borrowedTextCall (callee : Name) : MetaM (Option TextOp) := do
  let value := (← getConstInfo callee).value?.map Expr.consumeMData
  let pointsTo (builtin : Name) := callee == builtin || value == some (mkConst builtin)
  if pointsTo ``AeneasBorrowedText.isEmpty then return some .isEmpty
  if pointsTo ``AeneasBorrowedText.toOwned then return some .toOwned
  if pointsTo ``AeneasBorrowedText.trim then return some .trim
  if pointsTo ``AeneasBorrowedText.borrowOwned then return some .asStr
  return none

private def reifyOptionalBranches {α : Type} (label : String) (discrType motive : Expr)
    (alternatives : Array Expr) (rest : Expr) (onPresent onAbsent : Expr → ExportM α) :
    ExportM (α × α) := do
  let .lam _ _ target .default := motive
    | throwError "expected explicit {label} motive"
  unless !target.hasLooseBVar 0 && alternatives.size == 2 do
    throwError "expected nondependent exhaustive {label} matcher"
  let payloadType := discrType.getAppArgs[0]!
  let nonePattern := mkApp (mkConst ``Option.none [.zero]) payloadType
  let somePattern := mkApp2 (mkConst ``Option.some [.zero]) payloadType (.bvar 0)
  let mut rest := rest
  let mut present : Option α := none
  let mut absent : Option α := none
  for i in [:alternatives.size] do
    let .forallE _ altType next _ := rest | throwError "missing {label} alternative type"
    let .forallE _ binderType patternType .default := altType
      | throwError "expected {label} alternative binder"
    let .lam _ actualType body .default := alternatives[i]!
      | throwError "expected explicit {label} alternative"
    unless (← isDefEq actualType binderType) && patternType.getAppFn == .bvar (i+2) &&
        patternType.getAppNumArgs == 1 do
      throwError "unsupported dependent {label} alternative"
    let pattern := patternType.getAppArgs[0]!
    if pattern == somePattern then
      unless present.isNone && (← isDefEq binderType payloadType) do
        throwError "invalid {label} Some alternative"
      present := some (← onPresent body)
    else if pattern == nonePattern then
      unless absent.isNone && binderType == mkConst ``Unit do
        throwError "invalid {label} None alternative"
      absent := some (← onAbsent body)
    else throwError "unknown {label} constructor pattern"
    rest := next
  let (some someBranch, some noneBranch) := (present, absent)
    | throwError "expected both {label} alternatives"
  return (someBranch, noneBranch)

private def textLiteral (e : Expr) (expected : Option Scalar) : ExportM ScalarExpr := do
  unless head e ``Aeneas.Std.toStr 2 do throwError "expected a literal str argument"
  let args := e.getAppArgs
  let .lit (.strVal text) := args[0]! | throwError "expected a closed borrowed string literal"
  unless expected.all (· == .str) do throwError "borrowed string literal type mismatch"
  let sourceBound := args[1]!
  let .forallE _ _ (.forallE _ boundType _ _) _ := (← getConstInfo ``Aeneas.Std.toStr).type
    | throwError "expected exact Aeneas toStr signature"
  unless !sourceBound.hasLooseBVars && !sourceBound.hasFVar &&
      (← isDefEq (← inferType sourceBound) (boundType.instantiate1 args[0]!)) do
    throwError "expected a closed source UTF-8 width proof"
  if bound : text.toByteArray.size ≤ Aeneas.Std.U32.max then
    return .strLiteral text bound
  else
    throwError "borrowed string literal exceeds U32 byte width"

mutual
private partial def expression (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) (expected : Option Scalar := none) : ExportM ScalarExpr := do
  if fuel == 0 then throwError "scalar expression depth exceeded"
  let e := e.consumeMData
  if let .bvar i := e then
    let some (some value) := ctx[i]? | throwError "out-of-scope or unsupported scalar value"
    if let some (.record id) := expected then
      if let .record actual := value.2 then
        unless actual == id do throwError "nominal expression type mismatch"
      if let .unit := value.2 then
        if (← getRecords)[id]!.erased then return .record id []
    return value.1
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    let value ← expression ctx (fuel-1) value (some ty)
    unless isPlace value do throwError "expression let requires an immutable place"
    return ← expression (some (value,ty) :: ctx) (fuel-1) body expected
  if let .const constructor [] := e then
    if let .ctorInfo info ← getConstInfo constructor then
      if let .enumeration id ← scalar (mkConst info.induct) then
        let some (_,tag) := (← getEnums)[id]!.constructors.find? (·.1 == constructor)
          | throwError "unknown functional enum constructor identity"
        if let some ty := expected then
          unless ty == .enumeration id do throwError "functional enum nominal mismatch"
        if bound : tag < 4294967296 then return .enumLiteral id ⟨tag,bound⟩
        else throwError "functional enum tag out of range"
  -- Treat the generated direct observer as a candidate and check its exact
  -- meaning against the instance that provided the constructor tags.
  -- The generic observer `@read_discriminant E U32 inst x` that newer Aeneas
  -- prints, where `inst` is the instance the enum was admitted with.
  if (← read).payloadEnums && head e ``Aeneas.Std.Discriminant.read_discriminant 4 then
    let args := e.getAppArgs
    let .enumeration id ← scalar args[0]! | throwError "functional enum observer requires a checked fieldless enum"
    let info := (← getEnums)[id]!
    unless args[1]! == mkConst ``Aeneas.Std.U32 && args[2]!.consumeMData == mkConst info.observer do
      throwError "functional enum observer identity mismatch"
    let operand ← expression ctx (fuel-1) args[3]! (some (.enumeration id))
    unless (← operandType ctx operand) == .enumeration id && expected.all (· == .u32) do
      throwError "functional enum discriminant operand or result type mismatch"
    return .enumTag id operand
  if let .const observer [] := e.getAppFn then
    if e.getAppNumArgs == 1 && observer == .str observer.getPrefix "read_discriminant" then
      let .forallE _ domain range .default := (← getConstInfo observer).type
        | throwError "functional enum observer requires a unary monomorphic signature"
      unless domain == mkConst observer.getPrefix && (← isDefEq range (mkConst ``Aeneas.Std.U32)) do
        throwError "functional enum observer requires its nominal U32 signature"
      let .enumeration id ← scalar domain
        | throwError "functional enum observer requires a checked fieldless enum"
      let info := (← getEnums)[id]!
      let same ← withLocalDeclD `item domain fun item => do
        let exact := mkAppN (mkConst ``Aeneas.Std.Discriminant.read_discriminant [.zero,.zero])
          #[domain, mkConst ``Aeneas.Std.U32, mkConst info.observer, item]
        withTransparency .all (isDefEq (mkApp (mkConst observer) item) exact)
      unless same do throwError "functional enum observer identity mismatch"
      let operand ← expression ctx (fuel-1) e.getAppArgs[0]! (some (.enumeration id))
      unless (← operandType ctx operand) == .enumeration id && expected.all (· == .u32) do
        throwError "functional enum discriminant operand or result type mismatch"
      return .enumTag id operand
  if ((← read).privateStrLiterals || (← read).mutString) && head e ``Aeneas.Std.toStr 2 then
    return ← textLiteral e expected
  if head e ``Aeneas.Std.alloc.vec.Vec.new 1 then
    let .vector element ← scalar (← inferType e)
      | throwError "expected typed Vec::new result"
    if let some ty := expected then
      unless ty == .vector element do throwError "Vec::new element type mismatch"
    return .vectorEmpty element
  if e == mkConst ``Unit.unit then
    if let some (.record id) := expected then
      if (← getRecords)[id]!.erased then return .record id []
    return .unit
  if e == mkConst ``Bool.true then return .boolean true
  if e == mkConst ``Bool.false then return .boolean false
  if ((← read).resultInputs || (← read).signedRem || (← read).wordBits || (← read).checkedWords) && head e ``Aeneas.Std.I32.ofInt 2 then
    let raw := e.getAppArgs[0]!
    let some n ← Lean.Meta.getIntValue? raw | throwError "expected i32 literal"
    unless expected.all (· == .i32) && (← isDefEq raw (Lean.toExpr n)) do
      throwError "unexpected i32 literal type or instance"
    if h : -2147483648 ≤ n ∧ n < 2147483648 then return .signedLiteral n h
    else throwError "i32 literal out of range"
  if head e ``Aeneas.Std.U8.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u8 literal"
    if h : n < 256 then return .byteLiteral ⟨n,h⟩ else throwError "u8 literal out of range"
  if head e ``Aeneas.Std.U64.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u64 literal"
    if h : n < 18446744073709551616 then return .longLiteral ⟨n,h⟩ else throwError "u64 literal out of range"
  if (← read).privateVectorLength && head e ``Aeneas.Std.alloc.vec.Vec.len 2 then
    let args := e.getAppArgs
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) args[0]!)
    let .vector element := vectorType | throwError "expected typed Vec::len input"
    let vector ← expression ctx (fuel-1) args[1]! (some vectorType)
    unless (← operandType ctx vector) == vectorType && expected.all (· == .usize) do
      throwError "functional Vec::len operand or result type mismatch"
    return .vectorLength element vector
  if head e ``Aeneas.Std.Slice.len 2 then
    unless (← scalar e.getAppArgs[0]!) == .u8 do throwError "expected Slice U8 length element"
    let slice ← expression ctx (fuel-1) e.getAppArgs[1]! (some .bytes)
    unless (← operandType ctx slice) == .bytes do throwError "expected Slice U8 length operand"
    return .byteSliceLength slice
  if (← read).checkedWords then
    let method : Option (CheckedOp × Scalar) :=
      if head e ``Aeneas.Std.U32.checked_add 2 then some (.add, .u32)
      else if head e ``Aeneas.Std.U32.checked_sub 2 then some (.sub, .u32)
      else if head e ``Aeneas.Std.U32.checked_mul 2 then some (.mul, .u32)
      else if head e ``Aeneas.Std.U32.checked_div 2 then some (.div, .u32)
      else if head e ``Aeneas.Std.U32.checked_rem 2 then some (.rem, .u32)
      else if head e ``Aeneas.Std.I32.checked_add 2 then some (.add, .i32)
      else if head e ``Aeneas.Std.I32.checked_sub 2 then some (.sub, .i32)
      else if head e ``Aeneas.Std.I32.checked_mul 2 then some (.mul, .i32)
      else if head e ``Aeneas.Std.I32.checked_div 2 then some (.div, .i32)
      else if head e ``Aeneas.Std.I32.checked_rem 2 then some (.rem, .i32)
      else none
    if let some (op, ty) := method then
      if ty == .i32 && op == .rem then
        throwError "signed checked remainder has no Rust agreement at the minimum value"
      let args := e.getAppArgs
      let a ← expression ctx (fuel-1) args[0]! (some ty)
      let b ← expression ctx (fuel-1) args[1]! (some ty)
      unless expected == some (.option ty) && (← operandType ctx a) == ty && (← operandType ctx b) == ty do
        throwError "unexpected checked word operands"
      return .checked op a b
  if (← read).wordBits then
    -- Resolve only the pinned, total stdlib definitions. An extracted
    -- axiom such as wrapping_neg cannot authorize a computation.
    let method : Option (WrapOp × Scalar) :=
      if head e ``Aeneas.Std.core.num.U32.wrapping_add 2 then some (.add,.u32)
      else if head e ``Aeneas.Std.core.num.U32.wrapping_sub 2 then some (.sub,.u32)
      else if head e ``Aeneas.Std.core.num.U32.wrapping_mul 2 then some (.mul,.u32)
      else if head e ``Aeneas.Std.core.num.U32.wrapping_shl 2 then some (.shl,.u32)
      else if head e ``Aeneas.Std.core.num.U32.wrapping_shr 2 then some (.shr,.u32)
      else if head e ``Aeneas.Std.core.num.I32.wrapping_add 2 then some (.add,.i32)
      else if head e ``Aeneas.Std.core.num.I32.wrapping_sub 2 then some (.sub,.i32)
      else if head e ``Aeneas.Std.core.num.I32.wrapping_mul 2 then some (.mul,.i32)
      else if head e ``Aeneas.Std.core.num.I32.wrapping_shl 2 then some (.shl,.i32)
      else if head e ``Aeneas.Std.core.num.I32.wrapping_shr 2 then some (.shr,.i32)
      else none
    if let some (op, ty) := method then
      let args := e.getAppArgs
      let rhs := op.rightType ty
      let a ← expression ctx (fuel-1) args[0]! (some ty)
      let b ← expression ctx (fuel-1) args[1]! (some rhs)
      unless expected == some ty && (← operandType ctx a) == ty && (← operandType ctx b) == rhs do
        throwError "unexpected wrapping word operands"
      return .wrap op a b
  if (← read).wordBits && (head e ``HAnd.hAnd 6 || head e ``HOr.hOr 6 ||
      head e ``HXor.hXor 6 || head e ``Complement.complement 3) then
    let args := e.getAppArgs
    let unary := args.size == 3
    let ty ← scalar args[0]!
    -- Lean elaborates the output parameter to the underlying scalar family.
    -- Keep the source operand aliases and the precise typeclass instance.
    let signed := ty == .i32
    let width := mkConst (if signed then ``Aeneas.Std.IScalarTy.I32 else ``Aeneas.Std.UScalarTy.U32)
    let family := mkConst (if signed then ``Aeneas.Std.IScalar else ``Aeneas.Std.UScalar)
    unless (ty == .u32 || signed) && expected == some ty &&
        (unary || ((args[1]! == args[0]! || args[1]! == mkApp family width) && args[2]! == mkApp family width)) do
      throwError "expected a homogeneous i32 or u32 bitwise expression"
    let inst := if unary then
        if signed then ``Aeneas.Std.instComplementIScalar else ``Aeneas.Std.instComplementUScalar
      else if head e ``HAnd.hAnd 6 then
        if signed then ``Aeneas.Std.instHAndIScalar else ``Aeneas.Std.instHAndUScalar
      else if head e ``HOr.hOr 6 then
        if signed then ``Aeneas.Std.instHOrIScalar else ``Aeneas.Std.instHOrUScalar
      else
        if signed then ``Aeneas.Std.instHXorIScalar else ``Aeneas.Std.instHXorUScalar
    unless args[if unary then 1 else 3]! == mkApp (mkConst inst) width do
      throwError "expected an Aeneas bitwise instance"
    let left ← expression ctx (fuel-1) args[if unary then 2 else 4]! (some ty)
    unless (← operandType ctx left) == ty do throwError "wrong bitwise left operand type"
    if unary then return .complement left
    let right ← expression ctx (fuel-1) args[5]! (some ty)
    unless (← operandType ctx right) == ty do throwError "wrong bitwise right operand type"
    let op : WordOp := if head e ``HAnd.hAnd 6 then .and else if head e ``HOr.hOr 6 then .or else .xor
    return .word op left right
  if (← read).signedCasts && head e ``Aeneas.Std.UScalar.hcast 3 then
    let args := e.getAppArgs
    unless args[0]! == mkConst ``Aeneas.Std.UScalarTy.U32 &&
        args[1]! == mkConst ``Aeneas.Std.IScalarTy.I32 do
      throwError "expected an unsigned u32 to i32 cast"
    let value ← expression ctx (fuel-1) args[2]! (some .u32)
    unless (← operandType ctx value) == .u32 do throwError "expected a u32 operand"
    return .cast .i32 value
  if (← read).signedCasts && head e ``Aeneas.Std.IScalar.hcast 3 then
    let args := e.getAppArgs
    unless args[0]! == mkConst ``Aeneas.Std.IScalarTy.I32 &&
        args[1]! == mkConst ``Aeneas.Std.UScalarTy.U32 do
      throwError "expected a signed i32 to u32 cast"
    let value ← expression ctx (fuel-1) args[2]! (some .i32)
    unless (← operandType ctx value) == .i32 do throwError "expected an i32 operand"
    return .cast .u32 value
  -- The two standard From functions are definitionally the same zero
  -- extension as a cast. Check their actual argument types before reifying.
  if head e ``Aeneas.Std.core.convert.num.FromU64U8.from 1 ||
      head e ``Aeneas.Std.core.convert.num.FromU64U32.from 1 then
    let src : Scalar := if head e ``Aeneas.Std.core.convert.num.FromU64U8.from 1 then .u8 else .u32
    let value ← expression ctx (fuel-1) e.getAppArgs[0]! (some src)
    unless expected.all (· == .u64) && (← operandType ctx value) == src do
      throwError "unexpected unsigned From conversion"
    return .cast .u64 value
  if head e ``Aeneas.Std.UScalar.cast 3 then
    let args := e.getAppArgs
    let long := mkConst ``Aeneas.Std.UScalarTy.U64
    if args[0]! == long || args[1]! == long then
      let widening := args[1]! == long
      let short := if widening then args[0]! else args[1]!
      let small ← if short == mkConst ``Aeneas.Std.UScalarTy.U8 then pure Scalar.u8
        else if short == mkConst ``Aeneas.Std.UScalarTy.U32 then pure Scalar.u32
        else throwError "expected a u64 cast to or from u8 or u32"
      let (src, dst) := if widening then (small, Scalar.u64) else (Scalar.u64, small)
      let value ← expression ctx (fuel-1) args[2]! (some src)
      unless expected.all (· == dst) && (← operandType ctx value) == src do
        throwError "unexpected u64 conversion type"
      return if widening then .cast .u64 value else .narrowLong dst value
    if (← read).textMaps && args[0]! == mkConst ``Aeneas.Std.UScalarTy.Usize &&
        args[1]! == mkConst ``Aeneas.Std.UScalarTy.U32 then
      return .cast .u32 (← expression ctx (fuel-1) args[2]! (some .usize))
    unless args[0]! == mkConst ``Aeneas.Std.UScalarTy.U8 || args[0]! == mkConst ``Aeneas.Std.UScalarTy.U32 do
      throwError "unsupported fixed unsigned cast source"
    let target ← if args[1]! == mkConst ``Aeneas.Std.UScalarTy.U8 then pure Scalar.u8
      else if args[1]! == mkConst ``Aeneas.Std.UScalarTy.U32 then pure Scalar.u32
      else if args[1]! == mkConst ``Aeneas.Std.UScalarTy.Usize then do
        unless args[0]! == mkConst ``Aeneas.Std.UScalarTy.U32 && (← read).sourceTarget.isSome do
          throwError "usize cast requires source provenance and u32 input"
        pure Scalar.usize
      else throwError "unsupported fixed unsigned cast target"
    return .cast target (← expression ctx (fuel-1) args[2]!)
  -- Aeneas uses reducible library definitions for these Rust constants.
  -- The source certificate checks the literal against the original definition.
  if e == mkConst ``Aeneas.Std.core.num.U8.MAX then return .byteLiteral ⟨255, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U8.MIN then return .byteLiteral ⟨0, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U8.BITS then return .literal ⟨8, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U64.MAX then return .longLiteral ⟨18446744073709551615, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U64.MIN then return .longLiteral ⟨0, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U64.BITS then return .literal ⟨64, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U32.MAX then return .literal ⟨4294967295, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U32.MIN then return .literal ⟨0, by decide⟩
  if e == mkConst ``Aeneas.Std.core.num.U32.BITS then return .literal ⟨32, by decide⟩
  if head e ``Aeneas.Std.U32.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u32 literal"
    if h : n < 4294967296 then return .literal ⟨n,h⟩ else throwError "u32 literal out of range"
  let a := e.getAppArgs
  if (← read).privateEnumResult &&
      (head e ``Aeneas.Std.core.result.Result.Ok 3 || head e ``Aeneas.Std.core.result.Result.Err 3) then
    let resultType := mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) a[0]! a[1]!
    let .enumResult id ← scalar resultType
      | throwError "expected checked enum result constructor"
    unless expected.all (· == .enumResult id) do throwError "functional enum result constructor type mismatch"
    if head e ``Aeneas.Std.core.result.Result.Err 3 then
      unless a[2]!.consumeMData == mkConst ``Unit.unit do
        throwError "functional enum result requires the exact Unit error constructor"
      return .enumResultErr id
    let value ← expression ctx (fuel-1) a[2]! (some (.enumeration id))
    unless (← operandType ctx value) == .enumeration id do
      throwError "functional enum result success type mismatch"
    return .enumResultOk id value
  if head e ``Aeneas.Std.core.result.Result.Ok 3 || head e ``Aeneas.Std.core.result.Result.Err 3 then
    let .result okTy errTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) a[0]! a[1]!)
      | throwError "unsupported functional Result constructor"
    unless expected.all (· == .result okTy errTy) do throwError "result expression type mismatch"
    if head e ``Aeneas.Std.core.result.Result.Ok 3 then
      let value ← expression ctx (fuel-1) a[2]! (some okTy)
      unless (← operandType ctx value) == okTy do throwError "result Ok payload type mismatch"
      return .resultOk errTy value
    let value ← expression ctx (fuel-1) a[2]! (some errTy)
    unless (← operandType ctx value) == errTy do throwError "result Err payload type mismatch"
    return .resultErr okTy value
  if head e ``Option.none 1 || head e ``Option.some 2 then
    let optionType ← scalar (mkApp (mkConst ``Option [.zero]) a[0]!)
    match optionType with
    | .optionalU32 =>
      unless expected.all (· == .optionalU32) do throwError "functional optional u32 constructor type mismatch"
      if head e ``Option.none 1 then return .optionalU32None
      let payload ← expression ctx (fuel-1) a[1]! (some .u32)
      unless (← operandType ctx payload) == .u32 do throwError "functional optional u32 payload type mismatch"
      return .optionalU32Some payload
    | .optionalRecord id =>
      unless expected.all (· == .optionalRecord id) do
        throwError "functional optional record constructor type mismatch"
      if head e ``Option.none 1 then return .optionalRecordNone id
      let payload ← expression ctx (fuel-1) a[1]! (some (.record id))
      unless (← operandType ctx payload) == .record id do
        throwError "functional optional record payload type mismatch"
      let fields ← checkedOptionalShapes id
      return .optionalRecordSome id fields payload
    | .option payload =>
      unless expected.all (· == .option payload) do throwError "option expression type mismatch"
      if head e ``Option.none 1 then return .none payload
      let value ← expression ctx (fuel-1) a[1]! (some payload)
      unless (← operandType ctx value) == payload do throwError "option payload type mismatch"
      return .some value
    | _ => throwError "unsupported functional Option constructor"
  if head e ``Bool.not 1 then return .not (← expression ctx (fuel-1) a[0]!)
  if !(← read).wordBits then
    if head e ``HAnd.hAnd 6 || head e ``HOr.hOr 6 || head e ``HXor.hXor 6 then
      let u32 := mkConst ``Aeneas.Std.U32
      unless (← isDefEq a[0]! u32) && (← isDefEq a[1]! u32) && (← isDefEq a[2]! u32) do
        throwError "bitwise operators are currently limited to u32"
      unless expected.all (· == .u32) do throwError "bitwise result type mismatch"
      let op := if head e ``HAnd.hAnd 6 then WordOp.and else if head e ``HOr.hOr 6 then WordOp.or else WordOp.xor
      -- The operator's meaning is not trusted here: source_eq proves it in the kernel.
      let left ← expression ctx (fuel-1) a[4]! (some .u32)
      let right ← expression ctx (fuel-1) a[5]! (some .u32)
      unless (← operandType ctx left) == .u32 && (← operandType ctx right) == .u32 do
        throwError "bitwise operand type mismatch"
      return .word op left right
    if head e ``Aeneas.Std.core.num.U32.wrapping_add 2 || head e ``Aeneas.Std.core.num.U32.wrapping_sub 2 ||
        head e ``Aeneas.Std.core.num.U32.wrapping_mul 2 ||
        head e ``Aeneas.Std.core.num.U32.wrapping_shl 2 || head e ``Aeneas.Std.core.num.U32.wrapping_shr 2 then
      unless expected.all (· == .u32) do throwError "wrapping result type mismatch"
      let left ← expression ctx (fuel-1) a[0]! (some .u32)
      let right ← expression ctx (fuel-1) a[1]! (some .u32)
      unless (← operandType ctx left) == .u32 && (← operandType ctx right) == .u32 do
        throwError "wrapping operand type mismatch"
      let op := if head e ``Aeneas.Std.core.num.U32.wrapping_add 2 then WrapOp.add
        else if head e ``Aeneas.Std.core.num.U32.wrapping_sub 2 then .sub
        else if head e ``Aeneas.Std.core.num.U32.wrapping_mul 2 then .mul
        else if head e ``Aeneas.Std.core.num.U32.wrapping_shl 2 then .shl else .shr
      return .wrap op left right
    if head e ``Complement.complement 3 then
      unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) do throwError "bitwise not is currently limited to u32"
      unless expected.all (· == .u32) do throwError "bitwise not result type mismatch"
      let value ← expression ctx (fuel-1) a[2]! (some .u32)
      unless (← operandType ctx value) == .u32 do throwError "bitwise not operand type mismatch"
      return .complement value
  if head e ``BEq.beq 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    return .equal left right
  if head e ``bne 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    return .different left right
  if head e ``Decidable.decide 2 then return ← proposition ctx (fuel-1) a[0]!
  if head e ``Prod.mk 4 then
    let .record id ← scalar (mkApp2 (mkConst ``Prod [.zero,.zero]) a[0]! a[1]!)
      | throwError "expected product constructor type"
    let fields := (← getRecords)[id]!.fields
    return .record id [← expression ctx (fuel-1) a[2]! (some fields[0]!.ty),
      ← expression ctx (fuel-1) a[3]! (some fields[1]!.ty)]
  if head e ``Prod.fst 3 || head e ``Prod.snd 3 then
    let .record id ← scalar (mkApp2 (mkConst ``Prod [.zero,.zero]) a[0]! a[1]!)
      | throwError "expected product projection type"
    return .field id (if head e ``Prod.fst 3 then 0 else 1)
      (← expression ctx (fuel-1) a[2]! (some (.record id)))
  if let .proj structureName index base := e then
    if structureName == ``Prod then
      let operand ← expression ctx (fuel-1) base
      let .record id ← operandType ctx operand | throwError "expected product place"
      let layout := (← getRecords)[id]!
      unless layout.product && index < 2 do throwError "invalid product projection"
      return .field id index operand
    let .record id ← scalar (mkConst structureName) | throwError "expected nominal projection"
    return .field id index (← expression ctx (fuel-1) base (some (.record id)))
  if let .const declName [] := e.getAppFn then
    let env ← getEnv
    if let some projection := env.getProjectionFnInfo? declName then
      unless projection.numParams == 0 && !projection.fromClass && a.size == 1 do
        throwError "unsupported parameterized projection {declName}, params={projection.numParams}, class={projection.fromClass}, arity={a.size}"
      let .ctorInfo ctor ← getConstInfo projection.ctorName | throwError "expected ctor"
      let .record id ← scalar (mkConst ctor.induct) | throwError "expected record"
      return .field id projection.i (← expression ctx (fuel-1) a[0]! (some (.record id)))
    if let .ctorInfo ctor ← getConstInfo declName then
      let .record id ← scalar (mkConst ctor.induct) | throwError "expected record ctor"
      unless a.size == ctor.numFields do throwError "functional ctor field count"
      if (← read).wordPayloads && (!((← read).payloadRecords || (← read).taggedResults) || id == 0) then
        let records ← getRecords
        let index := id + ctor.cidx + 1
        let some arm := records[index]? | throwError "missing payload constructor"
        unless (← get).payloadBases.contains id && records[id]!.declName == ctor.induct &&
            arm.ctor == declName && expected.all (· == .record id) && arm.fields.size == a.size do
          throwError "payload constructor does not match the result"
        let args ← a.toList.zipIdx.mapM fun (arg, i) =>
          expression ctx (fuel-1) arg (some arm.fields[i]!.ty)
        let slots := records[id]!.fields.toList.zipIdx.map fun (_,i) =>
          if i == ctor.cidx then ScalarExpr.some (.record index args)
          else .none (.record (id+i+1))
        return .record id slots
      let layout := (← getRecords)[id]!
      unless layout.variants.isEmpty do
        let some tag := layout.variants.findIdx? (·.1 == declName) | throwError "unknown payload enum constructor"
        let slots := layout.variants[tag]!.2
        unless slots.size == a.size do throwError "payload enum constructor field count"
        let mut values := #[]
        for index in [:layout.fields.size] do
          if index == 0 then
            if bound : tag < 4294967296 then values := values.push (.literal ⟨tag, bound⟩)
            else throwError "payload enum tag out of range"
          else match slots.idxOf? index with
            | some k => values := values.push (← expression ctx (fuel-1) a[k]! (some layout.fields[index]!.ty))
            | none => values := values.push (← payloadSlotDefault layout.fields[index]!.ty)
        return .record id values.toList
      return .record id (← a.toList.zipIdx.mapM (fun (arg,index) => expression ctx (fuel-1) arg (some layout.fields[index]!.ty)))
    if a.isEmpty then
      if let some value ← literalConst? declName then return ← expression ctx (fuel-1) value expected
  throwError "unsupported scalar expression: {repr e}"
private partial def proposition (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) : ExportM ScalarExpr := do
  if fuel == 0 then throwError "scalar proposition depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if e == mkConst ``True then return .boolean true
  if e == mkConst ``False then return .boolean false
  if head e ``Not 1 then return .not (← proposition ctx (fuel-1) a[0]!)
  if head e ``Eq 3 || head e ``Ne 3 then
    if a[0]! == mkSort .zero then
      let left ← proposition ctx (fuel-1) a[1]!
      let right ← proposition ctx (fuel-1) a[2]!
      return if head e ``Eq 3 then .equal left right else .different left right
    if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
      return ← expression ctx (fuel-1) a[1]!
    let left ← expression ctx (fuel-1) a[1]!
    let right ← expression ctx (fuel-1) a[2]!
    refuseCollectionComparison ctx left right
    return if head e ``Eq 3 then .equal left right else .different left right
  if head e ``LT.lt 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .lt left right
    return .less left right
  if head e ``GT.gt 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .gt left right
    return .greater left right
  if head e ``LE.le 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .le left right
    return .lessEqual left right
  if head e ``GE.ge 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .longCmp .ge left right
    return .greaterEqual left right
  throwError "unsupported scalar proposition: {e}"
end
private def condition (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) : ExportM Condition := do
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return .atom (← expression ctx fuel a[1]!)
  if head e ``LT.lt 4 then
    let left ← expression ctx fuel a[2]!
    let right ← expression ctx fuel a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .atom (.longCmp .lt left right)
    return .less left right
  if head e ``GT.gt 4 then
    let left ← expression ctx fuel a[2]!
    let right ← expression ctx fuel a[3]!
    refuseCollectionComparison ctx left right
    if (← operandType ctx left) == .u64 then
      unless (← operandType ctx right) == .u64 do throwError "u64 comparison operand type mismatch"
      return .atom (.longCmp .gt left right)
    return .greater left right
  return .atom (← proposition ctx fuel e)
-- Aeneas may combine conditional assertions into pure Boolean formulas. Keep
-- those formulas as control flow: no new scalar operation or eager effectful
-- evaluation is introduced. Atomic predicates keep their existing encoding.
private partial def compoundPredicate (e : Expr) (fuel := 64) : Bool :=
  if fuel == 0 then false else
  let e := e.consumeMData
  if head e ``Or 2 || head e ``And 2 || head e ``Bool.or 2 || head e ``Bool.and 2 then true
  else if head e ``Not 1 || head e ``Bool.not 1 || head e ``Decidable.decide 2 then
    compoundPredicate e.getAppArgs[0]! (fuel-1)
  else if head e ``Eq 3 && e.getAppArgs[0]! == mkConst ``Bool &&
      e.getAppArgs[2]! == mkConst ``Bool.true then compoundPredicate e.getAppArgs[1]! (fuel-1)
  else false
private partial def branchPredicate {α : Type} (branch : Condition → α → α → α)
    (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (e : Expr) (yes no : α)
    (assertion := false) (boolean := false) : ExportM α := do
  if fuel == 0 then throwError "functional predicate depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if !compoundPredicate e fuel then
    let leaf ← if boolean then pure (.atom (← expression ctx fuel e))
      else if assertion then pure (.atom (← proposition ctx fuel e))
      else condition ctx fuel e
    return branch leaf yes no
  if (boolean && head e ``Bool.or 2) || (!boolean && head e ``Or 2) then
    let rest ← branchPredicate branch ctx (fuel-1) a[1]! yes no assertion boolean
    return ← branchPredicate branch ctx (fuel-1) a[0]! yes rest assertion boolean
  if (boolean && head e ``Bool.and 2) || (!boolean && head e ``And 2) then
    let rest ← branchPredicate branch ctx (fuel-1) a[1]! yes no assertion boolean
    return ← branchPredicate branch ctx (fuel-1) a[0]! rest no assertion boolean
  if (boolean && head e ``Bool.not 1) || (!boolean && head e ``Not 1) then
    return ← branchPredicate branch ctx (fuel-1) a[0]! no yes assertion boolean
  if boolean && head e ``Decidable.decide 2 then
    return ← branchPredicate branch ctx (fuel-1) a[0]! yes no assertion false
  if !boolean && head e ``Eq 3 && a[0]! == mkConst ``Bool && a[2]! == mkConst ``Bool.true then
    return ← branchPredicate branch ctx (fuel-1) a[1]! yes no assertion true
  throwError "unsupported compound functional predicate: {e}"

-- Keep literal indices in the same checked u32 → usize representation as
-- computed selectors. Only the caller knows that this is a subscript.
private def literalSubscript (kind : String) (e : Expr) : ExportM ScalarExpr := do
  unless (← read).sourceTarget.isSome do throwError "literal index requires source target provenance"
  let raw := e.getAppArgs[0]!
  let n := if head raw ``OfNat.ofNat 3 then raw.getAppArgs[1]! else raw
  let .lit (.natVal value) := n | throwError "expected a constant {kind} index"
  unless !raw.hasLooseBVars && !raw.hasFVar && (← isDefEq raw (mkRawNatLit value)) do
    throwError "expected a canonical index literal"
  if h : value < 4294967296 then
    modify (fun s => {s with usesLiteralIndex := true})
    return .cast .usize (.literal ⟨value,h⟩)
  throwError "constant {kind} index exceeds the u32 domain"

private def recordInlined (declName : Name) : ExportM Unit :=
  modify fun state => if state.inlined.contains declName then state
    else {state with inlined := state.inlined ++ [declName]}

private def ownedBySource (declName : Name) : ExportM Bool := do
  let env ← getEnv
  let some owner := env.getModuleIdxFor? declName | return false
  return env.header.moduleNames[owner.toNat]? == some (← read).sourceModule

private def validName (s : String) : Bool :=
  s.splitOn "." |>.all (fun p => !p.isEmpty && p.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !p.toList.head!.isDigit)

-- Read the actual From instance selected by the residual. The instance
-- supplies a pointer to a monomorphic source function. Keep that function
-- as a checked callee, since its evaluation may itself fail.
private def wordErrorConverter (inst target word : Expr) : ExportM String := do
  let .const instName [] := inst.consumeMData | throwError "expected a local word conversion instance"
  let .defnInfo defn ← getConstInfo instName | throwError "expected a defined word conversion instance"
  let ctor := defn.value.consumeMData
  unless (← ownedBySource instName) && validName instName.toString &&
      head ctor ``Aeneas.Std.core.convert.From.mk 3 &&
      ctor.getAppArgs[0]! == target && ctor.getAppArgs[1]! == word do
    throwError "expected the local word conversion dictionary"
  let .const converter [] := ctor.getAppArgs[2]!.consumeMData
    | throwError "expected a direct word conversion callee"
  let .const typeName [] := target | throwError "expected a nominal word error type"
  unless (← ownedBySource converter) && validName converter.toString &&
      converter.getPrefix == instName && instName.getPrefix == typeName ++ `Insts do
    throwError "word conversion is outside the selected instance"
  recordInlined instName
  return converter.toString

-- A Rust ? expression needs no runtime ControlFlow object. The original
-- flow and result binder stay hidden from the success continuation.
private def wordTryContinuation (alpha beta value body : Expr) (nested converted : Bool) :
    ExportM (Expr × Option String) := do
  let word := mkConst ``Aeneas.Std.U32
  let result := mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]
  let residual := mkApp2 result (mkConst ``Aeneas.Std.Never) word
  let successType := if nested then mkApp2 result word (mkConst ``Bool) else word
  let mut errorType := word
  if converted then
    let some layout := (← getRecords)[0]? | throwError "expected a local word error record"
    errorType := mkConst layout.declName
  let data := mkApp2 result successType errorType
  let flow := mkApp2 (mkConst ``Aeneas.Std.core.ops.control_flow.ControlFlow [.zero,.zero]) residual word
  let branch := mkApp3 (mkConst ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch [.zero,.zero]) word word (.bvar 0)
  unless alpha == flow && beta == data && value.consumeMData == branch do
    throwError "expected immediate word Result branch"
  let some m ← matchMatcherApp? body.consumeMData | throwError "expected immediate control-flow matcher"
  AeneasScalarMatcher.requireShape m.numParams m.numDiscrs m.remaining.size m.alts.size false
  let .lam _ ty target .default := m.motive | throwError "expected explicit control-flow motive"
  unless ty == flow && target == mkApp (mkConst ``Aeneas.Std.Result [.zero]) data &&
      m.discrs[0]! == .bvar 0 && m.alts.size == 2 do
    throwError "expected immediate exhaustive word control-flow matcher"
  let .forallE _ _ (.forallE _ discr rest _) _ := (← getConstInfo m.matcherName).type
    | throwError "expected control-flow matcher binders"
  unless discr == flow do throwError "expected pinned word control-flow subject"
  let mut rest := rest
  let mut success : Option Expr := none
  let mut failure := false
  let mut converter := none
  for i in [:m.alts.size] do
    let .forallE _ (.forallE _ payload pattern .default) next _ := rest
      | throwError "expected control-flow constructor payload"
    let .lam _ actual arm .default := m.alts[i]! | throwError "expected explicit control-flow alternative"
    unless payload == actual && pattern.getAppFn == .bvar (i+2) && pattern.getAppNumArgs == 1 do
      throwError "unexpected control-flow pattern"
    let ctor := fun (ctorName : Name) => mkApp3 (mkConst ctorName [.zero,.zero]) residual word (.bvar 0)
    let term := pattern.getAppArgs[0]!
    if term == ctor ``Aeneas.Std.core.ops.control_flow.ControlFlow.Continue && actual == word && success.isNone then
      success := some arm
    else if term == ctor ``Aeneas.Std.core.ops.control_flow.ControlFlow.Break && actual == residual && !failure then
      let identity := mkApp (mkConst ``Aeneas.Std.core.convert.FromSame [.zero]) word
      let convert := mkConst ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        [.zero,.zero,.zero]
      if converted then
        let call := arm.consumeMData
        unless call.getAppNumArgs == 5 &&
            call == mkApp5 convert successType word errorType call.getAppArgs[3]! (.bvar 0) do
          throwError "expected original residual at word conversion"
        converter := some (← wordErrorConverter call.getAppArgs[3]! errorType word)
      else
        unless arm.consumeMData == mkApp5 convert successType word word identity (.bvar 0) do
          throwError "expected unchanged word Result residual"
      failure := true
    else throwError "unexpected control-flow constructor"
    rest := next
  let some arm := success | throwError "missing word Result continuation"
  unless failure do throwError "missing word Result residual"
  return (arm, converter)

/-- Reads of a field of a record literal, left by inlining a call that was
given that literal, become the field's value (`{side := x}.side` is `x`). -/
private def reduceRecordProjections (env : Environment) (e : Expr) : Expr :=
  e.replace fun sub =>
    let field := fun (structName : Name) (index : Nat) (value : Expr) =>
      if isStructure env structName then
        let ctor := getStructureCtor env structName
        if value.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then
          value.getAppArgs[ctor.numParams + index]?
        else none
      else none
    if let .proj structName index value := sub then field structName index value
    else if let .const projName _ := sub.getAppFn then
      if let some info := env.getProjectionFnInfo? projName then
        if info.fromClass || sub.getAppNumArgs != info.numParams + 1 then none
        else if let some (.ctorInfo c) := env.find? info.ctorName then
          field c.induct info.i sub.getAppArgs[info.numParams]!
        else none
      else none
    else none

/-- Preserve the call edge instead of unrolling a generic body. Only the
closed type and its concrete local dictionary are fixed. Runtime arguments
are still checked by the ordinary first-order call reader. -/
private def instanceCall (e : Expr) : ExportM (String × Expr × Array Expr) := do
  let .const fn [.zero] := e.getAppFn | throwError "expected one closed source universe"
  let args := e.getAppArgs
  unless args.size > 2 do throwError "expected a closed instance and runtime operands"
  let .const carrier [] := args[0]!.consumeMData | throwError "expected a closed nominal carrier"
  let .const dict [] := args[1]!.consumeMData | throwError "expected a named source dictionary"
  let env ← getEnv
  for n in [fn,carrier,dict] do
    unless validName n.toString && n.toString.toName == n && (← ownedBySource n) do
      throwError "instance declaration is outside selected source: {n}"
  let .defnInfo f ← getConstInfo fn | throwError "expected a defined generic function"
  let .defnInfo d ← getConstInfo dict | throwError "expected a defined source dictionary"
  unless f.levelParams.length == 1 && d.levelParams.isEmpty && isStructure env carrier do
    throwError "expected a single type parameter and a nominal carrier"
  let ty := f.type.instantiateLevelParams f.levelParams [.zero]
  let .forallE _ sort rest .implicit := ty.consumeMData | throwError "expected implicit type argument"
  let .forallE _ traitTy _ .default := rest.consumeMData | throwError "expected explicit instance argument"
  let .const trait [.zero] := traitTy.getAppFn | throwError "expected a local trait application"
  unless sort == mkSort (.succ .zero) && isStructure env trait && (← ownedBySource trait) &&
      traitTy.getAppArgs == #[.bvar 0] && d.type == traitTy.instantiate1 (mkConst carrier) do
    throwError "expected the exact local trait instance for the carrier"
  unless d.value.consumeMData.isAppOf (getStructureCtor env trait).name do
    throwError "expected a concrete local trait dictionary"
  let instances := (← get).instances
  let selected ← match instances.find? (fun s => s.functionName == fn &&
      s.carrier == carrier && s.dictionary == dict) with
    | some prior => pure prior
    | none => do
      let key := s!"_closedInstance{instances.length}"
      unless instances.length < 256 && !env.contains key.toName do
        throwError "closed instance slot exhausted or shadowed"
      let slot : ClosedInstance := ⟨key, fn, carrier, dict⟩
      modify fun state => {state with instances := instances ++ [slot]}
      pure slot
  return (selected.key, ← inferType (selected.applyPrefix e.getAppFn), args.extract 2 args.size)

-- A partial_fixpoint definition need not be marked as a recursive
-- definition by Lean. Inspect only the RHS of its own unfolding theorem.
private def hasSelfCall (callee : Name) : MetaM Bool := do
  let some eqn ← getUnfoldEqnFor? callee (nonRec := true) | return false
  let rec self : Expr → Bool
    | .forallE _ _ rest _ => self rest
    | e => head e ``Eq 3 && e.getAppArgs[2]!.getUsedConstants.contains callee
  return self (← getConstInfo eqn).type

/-- Untrusted monomorphisation step. A call to a generic source function (one
with universe or non-explicit parameters, i.e. type and trait-instance
arguments) is replaced by its body at the call's arguments, and a trait method
read from a closed source trait instance is replaced by that instance's field.
The source proof unfolds the same definitions, so the kernel checks that the
inlined tree computes exactly the generic Rust call. Recursive generic
functions cannot be inlined. The separate closed-instance mode leaves
the call intact for the first-order resolver instead. With
`--inline-record-calls`, a monomorphic source call given a record literal is
inlined the same way. -/
private def monomorphiseStep (e : Expr) : ExportM (Option Expr) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let fieldOf (structName : Name) (index : Nat) (inst : Expr) (rest : Array Expr) : ExportM (Option Expr) := do
    if inst.hasLooseBVars || inst.hasFVar || inst.hasMVar then return none
    unless ← ownedBySource structName do return none
    let .const instName _ := inst.getAppFn | return none
    unless ← ownedBySource instName do return none
    let value ← withTransparency .all (whnf inst)
    unless isStructure (← getEnv) structName do return none
    let ctor := getStructureCtor (← getEnv) structName
    unless value.isAppOf ctor.name do throwError "trait instance did not reduce to its constructor: {instName}"
    let some field := value.getAppArgs[ctor.numParams + index]? | throwError "trait instance field out of range"
    recordInlined instName
    return some (mkAppN field rest).headBeta
  if let .proj structName index inst := fn then
    return ← fieldOf structName index inst args
  let .const callee _ := fn | return none
  -- The linked vector operation lives in the source module and has a
  -- type parameter. Keep the call intact so reify checks its definition,
  -- allocator, receiver and index before interpreting the operation.
  if (← read).frontRemove == some callee then return none
  let env ← getEnv
  if let some projection := env.getProjectionFnInfo? callee then
    if projection.fromClass || args.size <= projection.numParams then return none
    let .ctorInfo ctor ← getConstInfo projection.ctorName | return none
    return ← fieldOf ctor.induct projection.i args[projection.numParams]! (args.extract (projection.numParams+1) args.size)
  unless ← ownedBySource callee do return none
  -- Matchers carry implicit motives but are handled (and proved) as matches.
  if (← isMatcher callee) || callee.isInternalDetail then return none
  let info ← getConstInfo callee
  if (← read).closedInstances && !info.levelParams.isEmpty then
    unless (← read).genericModule do return none
    if ← hasSelfCall callee then return none
  let rec explicitOnly : Expr → Bool
    | .forallE _ _ rest .default => explicitOnly rest
    | .forallE .. => false
    | _ => true
  let env ← getEnv
  let recordLiteral := fun (arg : Expr) => match arg.getAppFn with
    | .const ctor _ => (env.find? ctor).any (fun | .ctorInfo c => isStructure env c.induct | _ => false)
    | _ => false
  let byRecord := (← read).inlineRecordCalls && args.any recordLiteral
  if info.levelParams.isEmpty && explicitOnly info.type && !byRecord then return none
  let .defnInfo definition := info | throwError "generic source function has no definition: {callee}"
  if definition.value.getUsedConstants.contains callee then
    throwError "recursive generic source function cannot be monomorphised: {callee}"
  if args.any (fun arg => arg.hasFVar || arg.hasMVar) then return none
  let some unfolded ← withTransparency .all (unfoldDefinition? e) | throwError "generic source function did not unfold: {callee}"
  recordInlined callee
  return some (reduceRecordProjections env unfolded.headBeta)

/-- `bind (bind v k') k` becomes `bind v (fun y => bind (k' y) k)`, so an
inlined generic body that is itself a bind chain reads as one flat chain. The
source proof rewrites with `Aeneas.Std.bind_assoc`. -/
private def reassociateBind (outer inner : Expr) : Option Expr :=
  let outerArgs := outer.getAppArgs
  let innerArgs := inner.getAppArgs
  let outerResult := if head outer ``Bind.bind 6 then outerArgs[3]! else outerArgs[1]!
  let (innerAlpha, innerCont, innerResultIndex, innerContIndex) :=
    if head inner ``Bind.bind 6 then (innerArgs[2]!, innerArgs[5]!, 3, 5) else (innerArgs[0]!, innerArgs[3]!, 1, 3)
  let rebuiltOuter := fun (value : Expr) =>
    let lifted := outerArgs.map (·.liftLooseBVars 0 1)
    let valueIndex := if head outer ``Bind.bind 6 then 4 else 2
    mkAppN outer.getAppFn (lifted.set! valueIndex value)
  let body := rebuiltOuter (mkApp (innerCont.liftLooseBVars 0 1) (.bvar 0)).headBeta
  some (mkAppN inner.getAppFn ((innerArgs.set! innerResultIndex outerResult).set! innerContIndex
    (.lam `y innerAlpha body .default)))

/-- `Result::unwrap`/`expect` (a match whose Err arm panics) and `unwrap_or` (a
match whose Err arm returns the default), with the Ok payload as local `locals`. -/
private def resultUnwrapSubject? (e : Expr) : Option (Expr × Expr × Expr) :=
  let a := e.getAppArgs
  if head e ``Aeneas.Std.core.result.Result.unwrap 4 then some (a[0]!, a[1]!, a[3]!)
  else if head e ``Aeneas.Std.core.result.Result.expect 5 then some (a[0]!, a[1]!, a[3]!)
  else none

/-- Names of the generated `BTreeMap` operations (bound to `AeneasTextMap`). -/
private def mapOp (callee : Name) (op : String) : Bool :=
  callee.toString.endsWith ("alloc.collections.btree.map." ++ op)

/-- A step of the model itself, as the generated operations unfold to. -/
private def modelOp (callee : Name) (op : Name) : Bool := callee == op

/-- A `BTreeMap<String, u32>` step: `new`, `contains_key` with a `&str` key,
`len`, or `insert` of a `String` key. -/
private def mapStepWith (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (callee : Name)
    (a : Array Expr) (expected : Option Scalar) : ExportM (Option Tree) := do
  if (modelOp callee ``AeneasTextMap.new || mapOp callee "BTreeMapKVGlobal.new") && a.size == 2 then
    unless expected == some .textMap do throwError "BTreeMap::new result type mismatch"
    return some .mapNew
  if modelOp callee ``AeneasTextMap.containsKey && a.size == 7 then
    unless expected == some .bool do throwError "contains_key result type mismatch"
    let m ← expression ctx fuel a[5]! (some .textMap)
    let k ← expression ctx fuel a[6]! (some .str)
    unless (← operandType ctx m) == .textMap && (← operandType ctx k) == .str do
      throwError "contains_key operand type mismatch"
    return some (.mapContains m k)
  if modelOp callee ``AeneasTextMap.len && a.size == 3 then
    unless expected == some .usize do throwError "len result type mismatch"
    let m ← expression ctx fuel a[2]! (some .textMap)
    unless (← operandType ctx m) == .textMap do throwError "len operand type mismatch"
    return some (.mapLen m)
  if modelOp callee ``AeneasTextMap.insert && a.size == 6 then
    let some (.record id) := expected | throwError "insert result type mismatch"
    let some product := (← getRecords)[id]? | throwError "missing insert product"
    unless product.product && product.fields.toList.map (·.ty) == [.option .u32, .textMap] do
      throwError "unexpected insert product"
    let m ← expression ctx fuel a[3]! (some .textMap)
    let k ← expression ctx fuel a[4]! (some .string)
    let v ← expression ctx fuel a[5]! (some .u32)
    unless (← operandType ctx m) == .textMap && (← operandType ctx k) == .string &&
        (← operandType ctx v) == .u32 do
      throwError "insert operand type mismatch"
    return some (.mapInsert id m k v)
  if (callee.toString.splitOn "alloc.collections.btree.map.").length > 1 ||
      callee.getPrefix == `AeneasTextMap then
    throwError "unsupported BTreeMap operation {callee} with {a.size} arguments"
  return none

private partial def reify (ctx : List (Option (ScalarExpr × Scalar))) (locals fuel : Nat) (e : Expr) (returning := false) (calls := false) (expected : Option Scalar := none) : ExportM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Aeneas.Std.Array.index_usize 4 then
    unless (← read).sourceTarget.isSome && expected == some .u32 &&
        (← scalar a[0]!) == .u32 && head a[2]! ``Aeneas.Std.Array.make 4 do
      throwError "expected a private fixed u32 array and a bound target"
    let init := a[2]!.getAppArgs
    unless (← scalar init[0]!) == .u32 && (← isDefEq a[1]! init[1]!) &&
        head init[1]! ``Aeneas.Std.Usize.ofNat 2 do
      throwError "expected a fixed u32 array with literal extent"
    let size := init[1]!.getAppArgs[0]!
    let size := if head size ``OfNat.ofNat 3 then size.getAppArgs[1]! else size
    let .lit (.natVal count) := size | throwError "nonliteral array extent"
    unless 0 < count && count ≤ 256 do throwError "fixed u32 array length outside 1..256"
    let mut rest := init[2]!.consumeMData
    let mut values := #[]
    for _ in [:count] do
      unless head rest ``List.cons 3 do throwError "expected a full literal list for fixed array"
      let args := rest.getAppArgs
      let value ← expression ctx (fuel-1) args[1]! (some .u32)
      unless (← operandType ctx value) == .u32 do throwError "expected u32 array element"
      match value with
      | .param _ | .local _ | .literal _ => values := values.push value
      | _ => throwError "expected an existing u32 value or literal array element"
      rest := args[2]!.consumeMData
    unless head rest ``List.nil 1 do throwError "excess fixed array elements"
    let index ← if head a[3]! ``Aeneas.Std.Usize.ofNat 2 then literalSubscript "array" a[3]!
      else expression ctx (fuel-1) a[3]! (some .usize)
    unless (← operandType ctx index) == .usize do throwError "expected a usize array index"
    modify (fun s => {s with usesWordArray := true})
    return .wordArrayGet values.toList index
  -- Reuse the checked usize comparison, including the bound target width.
  if head e ``Aeneas.Std.core.slice.Slice.is_empty 2 then
    unless (← read).sourceTarget.isSome && (← scalar a[0]!) == .u8 do
      throwError "expected Slice U8 emptiness test on a bound target"
    let slice ← expression ctx (fuel-1) a[1]! (some .bytes)
    unless (← operandType ctx slice) == .bytes && expected.all (· == .bool) do
      throwError "slice emptiness operand or result type mismatch"
    modify (fun s => {s with usesByteEmpty := true})
    return .ret (.equal (.byteSliceLength slice) (.cast .usize (.literal ⟨0, by decide⟩)))
  if head e ``Aeneas.Std.Slice.index_usize 3 then
    unless (← scalar a[0]!) == .u8 do throwError "expected Slice U8 index element"
    let slice ← expression ctx (fuel-1) a[1]! (some .bytes)
    let index ← if head a[2]! ``Aeneas.Std.Usize.ofNat 2 then literalSubscript "slice" a[2]!
      else expression ctx (fuel-1) a[2]! (some .usize)
    unless (← operandType ctx slice) == .bytes && (← operandType ctx index) == .usize do
      throwError "slice index operand type mismatch"
    return .byteSliceGet slice index
  if let some body := uncurryApplication e then
    return ← reify ctx locals (fuel-1) body returning calls expected
  if calls then
    if let some inlined ← monomorphiseStep e then
      return ← reify ctx locals (fuel-1) inlined returning calls expected
  if let .letE _ ty value body _ := e then
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value (some ty))) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body returning calls expected)
  if head e ``ite 5 then
    return ← branchPredicate Tree.branch ctx fuel a[1]!
      (← reify ctx locals (fuel-1) a[3]! returning calls expected)
      (← reify ctx locals (fuel-1) a[4]! returning calls expected)
  if let some matcher ← matchMatcherApp? e then
    let info ← getConstInfo matcher.matcherName
    if let .forallE _ _ (.forallE _ discrType _ _) _ := info.type then
      if head discrType ``Aeneas.Std.core.result.Result 2 && !(← read).privateEnumResult &&
          !(← read).resultInputs && !(← read).scalarResults && !(← read).taggedResults then
        let .result okTy errTy ← scalar discrType | throwError "expected result matcher subject"
        unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.size == 0 && matcher.alts.size == 2 do
          throwError "unsupported result matcher shape"
        let subject ← expression ctx fuel matcher.discrs[0]! (some (.result okTy errTy))
        unless (← operandType ctx subject) == .result okTy errTy do throwError "result matcher subject type mismatch"
        let .forallE _ _ (.forallE _ _ rest _) _ := info.type | throwError "expected result matcher alternatives"
        let types := discrType.getAppArgs
        let mut rest := rest
        let mut okArm : Option Tree := none
        let mut errArm : Option Tree := none
        for i in [:2] do
          let .forallE _ altType next _ := rest | throwError "missing result matcher alternative type"
          let .forallE _ binderType patternType _ := altType | throwError "unsupported result matcher alternative"
          let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit result matcher alternative"
          unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
            throwError "unsupported dependent result pattern"
          let pattern := patternType.getAppArgs[0]!
          let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) types[0]! types[1]! (.bvar 0)
          if pattern == patternFor ``Aeneas.Std.core.result.Result.Ok && okArm.isNone then
            unless (← scalar binderType) == okTy do throwError "result Ok binder type mismatch"
            okArm := some (← reify (some (.local locals, okTy) :: ctx) (locals+1) (fuel-1) body returning calls expected)
          else if pattern == patternFor ``Aeneas.Std.core.result.Result.Err && errArm.isNone then
            unless (← scalar binderType) == errTy do throwError "result Err binder type mismatch"
            errArm := some (← reify (some (.local locals, errTy) :: ctx) (locals+1) (fuel-1) body returning calls expected)
          else throwError "result matcher requires one Ok and one Err alternative"
          rest := next
        let (some okBranch, some errBranch) := (okArm, errArm)
          | throwError "result matcher requires one Ok and one Err alternative"
        return .matchResult subject okBranch errBranch
      if head discrType ``Option 1 then
        if let .option payload ← scalar discrType then
          unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.size == 0 && matcher.alts.size == 2 do
            throwError "unsupported option matcher shape"
          let subject ← expression ctx fuel matcher.discrs[0]! (some (.option payload))
          unless (← operandType ctx subject) == .option payload do throwError "option matcher subject type mismatch"
          let .forallE _ _ (.forallE _ _ rest _) _ := info.type | throwError "expected option matcher alternatives"
          let mut rest := rest
          let mut noArm : Option Tree := none
          let mut someArm : Option Tree := none
          for i in [:2] do
            let .forallE _ altType next _ := rest | throwError "missing option matcher alternative type"
            let .forallE _ binderType patternType _ := altType | throwError "unsupported option matcher alternative"
            let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit option matcher alternative"
            unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
              throwError "unsupported dependent option pattern"
            let pattern := patternType.getAppArgs[0]!
            if head pattern ``Option.none 1 && noArm.isNone then
              unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk none alternative"
              noArm := some (← reify (none :: ctx) locals (fuel-1) body returning calls expected)
            else if head pattern ``Option.some 2 && pattern.getAppArgs[1]! == .bvar 0 && someArm.isNone then
              unless (← scalar binderType) == payload do throwError "option payload binder type mismatch"
              someArm := some (← reify (some (.local locals,payload) :: ctx) (locals+1) (fuel-1) body returning calls expected)
            else throwError "option matcher requires one none and one some alternative"
            rest := next
          let (some no, some yes) := (noArm, someArm) | throwError "option matcher requires one none and one some alternative"
          return .matchOption subject no yes
  if let some matcher ← matchMatcherApp? e then
    AeneasScalarMatcher.requireShape matcher.numParams matcher.numDiscrs matcher.remaining.size matcher.alts.size false
    let info ← getConstInfo matcher.matcherName
    let .forallE _ _ rest _ := info.type | throwError "expected matcher motive"
    let .forallE _ discrType rest _ := rest | throwError "expected matcher discriminant"
    if ((← read).resultInputs || (← read).scalarResults || (← read).taggedResults) && head discrType ``Aeneas.Std.core.result.Result 2 then
      let .result first second ← scalar discrType | throwError "expected checked scalar Result matcher"
      let .lam _ _ target .default := matcher.motive | throwError "expected explicit scalar Result motive"
      unless !target.hasLooseBVar 0 && matcher.alts.size == 2 do
        throwError "expected nondependent exhaustive scalar Result matcher"
      let subject ← expression ctx fuel matcher.discrs[0]! (some (.result first second))
      unless (← operandType ctx subject) == .result first second do
        throwError "scalar Result matcher subject type mismatch"
      let types := discrType.getAppArgs
      let mut rest := rest
      let mut ok : Option Tree := none
      let mut err : Option Tree := none
      for i in [:matcher.alts.size] do
        let .forallE _ altType next _ := rest | throwError "missing scalar Result alternative type"
        let .forallE _ binderType patternType .default := altType
          | throwError "expected scalar Result payload binder"
        let .lam _ actualType body .default := matcher.alts[i]!
          | throwError "expected explicit scalar Result alternative"
        unless (← isDefEq actualType binderType) && patternType.getAppFn == .bvar (i+2) &&
            patternType.getAppNumArgs == 1 do
          throwError "unsupported dependent scalar Result alternative"
        let pattern := patternType.getAppArgs[0]!
        let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) types[0]! types[1]! (.bvar 0)
        if pattern == patternFor ``Aeneas.Std.core.result.Result.Ok then
          unless ok.isNone && (← isDefEq binderType types[0]!) do throwError "invalid scalar Result Ok alternative"
          ok := some (← reify (some (.local locals, first) :: ctx)
            (locals+1) (fuel-1) body returning calls expected)
        else if pattern == patternFor ``Aeneas.Std.core.result.Result.Err then
          unless err.isNone && (← isDefEq binderType types[1]!) do throwError "invalid scalar Result Err alternative"
          err := some (← reify (some (.local locals, second) :: ctx) (locals+1) (fuel-1) body returning calls expected)
        else throwError "unknown scalar Result constructor pattern"
        rest := next
      let (some okBranch, some errBranch) := (ok, err) | throwError "expected both scalar Result alternatives"
      return .matchResult subject okBranch errBranch
    if (← read).privateEnumResult && head discrType ``Aeneas.Std.core.result.Result 2 then
      let .enumResult id ← scalar discrType | throwError "expected checked enum Result matcher"
      let .lam _ _ target .default := matcher.motive | throwError "expected explicit enum Result motive"
      unless !target.hasLooseBVar 0 && matcher.alts.size == 2 do
        throwError "expected nondependent exhaustive enum Result matcher"
      let subject ← expression ctx fuel matcher.discrs[0]! (some (.enumResult id))
      unless (← operandType ctx subject) == .enumResult id do
        throwError "enum Result matcher subject type mismatch"
      let types := discrType.getAppArgs
      let mut rest := rest
      let mut ok : Option Tree := none
      let mut err : Option Tree := none
      for i in [:matcher.alts.size] do
        let .forallE _ altType next _ := rest | throwError "missing enum Result alternative type"
        let .forallE _ binderType patternType .default := altType
          | throwError "expected enum Result payload binder"
        let .lam _ actualType body .default := matcher.alts[i]!
          | throwError "expected explicit enum Result alternative"
        unless (← isDefEq actualType binderType) && patternType.getAppFn == .bvar (i+2) &&
            patternType.getAppNumArgs == 1 do
          throwError "unsupported dependent enum Result alternative"
        let pattern := patternType.getAppArgs[0]!
        let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) types[0]! types[1]! (.bvar 0)
        if pattern == patternFor ``Aeneas.Std.core.result.Result.Ok then
          unless ok.isNone && (← isDefEq binderType types[0]!) do throwError "invalid enum Result Ok alternative"
          ok := some (← reify (some (.local locals, .enumeration id) :: ctx)
            (locals+1) (fuel-1) body returning calls expected)
        else if pattern == patternFor ``Aeneas.Std.core.result.Result.Err then
          unless err.isNone && binderType == mkConst ``Unit do throwError "invalid enum Result Err alternative"
          err := some (← reify (some (.unit, .unit) :: ctx) locals (fuel-1) body returning calls expected)
        else throwError "unknown enum Result constructor pattern"
        rest := next
      let (some okBranch, some errBranch) := (ok, err) | throwError "expected both enum Result alternatives"
      return .matchEnumResult id ((← getEnums)[id]!.constructors.toList.map Prod.snd) subject okBranch errBranch
    if ((← read).privateOptionalRecord || (← read).privateOptionalU32Match) && head discrType ``Option 1 then
      let optionType ← scalar discrType
      let armPlan : Option (Scalar × (ScalarExpr → Tree → Tree → Tree)) ← match optionType with
        | .optionalU32 =>
          pure (if (← read).privateOptionalU32Match then some (.u32, Tree.matchOptionalU32) else none)
        | .optionalRecord id => do
          let fields ← checkedOptionalShapes id
          pure (some (.record id, Tree.matchOptionalRecord id fields))
        | _ => pure none
      if let some (payload, dispatch) := armPlan then
        let label := if optionType == .optionalU32 then "optional u32" else "optional record"
        let subject ← expression ctx fuel matcher.discrs[0]! (some optionType)
        unless (← operandType ctx subject) == optionType do
          throwError "{label} matcher subject type mismatch"
        let (someBranch, noneBranch) ← reifyOptionalBranches label discrType matcher.motive matcher.alts rest
          (fun body => reify (some (.local locals, payload) :: ctx) (locals+1) (fuel-1)
            body returning calls expected)
          (fun body => reify (none :: ctx) locals (fuel-1) body returning calls expected)
        return dispatch subject someBranch noneBranch
    let policy ← read
    let nestedRead := policy.nestedPayloads && policy.payloadReads
    let bases := (← get).payloadBases
    let payloadMatch ← if policy.taggedResults then do
        pure ((← get).payloadType == discrType.getAppFn.constName? && (← get).payloadType.isSome)
      else if nestedRead then do
        pure ((← scalar discrType) matches .record _)
      else if policy.payloadPairs || policy.payloadRecords then do
        pure ((← scalar discrType) == .record 0)
      else pure policy.payloadReads
    if payloadMatch then
      let .lam _ _ target .default := matcher.motive | throwError "expected an explicit payload motive"
      let records ← getRecords
      let .record base ← scalar discrType | throwError "expected a direct exhaustive payload read"
      let extra := if policy.payloadRecords then 1 else 0
      unless !target.hasLooseBVar 0 && (policy.taggedResults || locals == 0 ||
          ((policy.payloadPairs || policy.payloadRecords || nestedRead) && locals == 1)) &&
          (if nestedRead || policy.taggedResults then
             bases.contains base && records[base]!.fields.size == matcher.alts.size
           else base == 0 && records.size == matcher.alts.size + 1 + extra) do
        throwError "expected a direct exhaustive payload read"
      let subject ← expression ctx fuel matcher.discrs[0]! (some (.record base))
      match subject with
      | .local i =>
        unless policy.taggedResults do throwError "expected a payload parameter"
        unless i+1 == locals && (← operandType ctx subject) == .record base do
          throwError "expected a fresh tagged Result error"
      | .param index =>
        unless index == locals do throwError "expected payload arguments in order"
      | .field id _ (.local 0) =>
        if nestedRead then
          unless base != 0 && id > 0 && id ≤ records[0]!.fields.size && locals == 1 &&
              (← operandType ctx subject) == .record base do throwError "expected a nested payload field"
        else
          unless policy.payloadRecords && locals == 1 && id + 1 == records.size &&
              (← operandType ctx (.local 0)) == .record id && (← operandType ctx subject) == .record 0 do
            throwError "expected the payload of the fresh record"
      | _ => throwError "expected a payload parameter"
      -- The matcher type records which constructor the alternative actually
      -- binds. A source-level arm number alone is not a variant identity.
      let mut rest := rest
      let mut arms : Array (Option Tree) := Array.replicate matcher.alts.size none
      for i in [:matcher.alts.size] do
        let .forallE _ alt next _ := rest | throwError "missing payload alternative"
        let mut patternType := alt
        let mut body := matcher.alts[i]!
        let mut types := #[]
        while patternType.isForall do
          let .forallE _ t result .default := patternType | throwError "invalid payload binder"
          let .lam _ actual inner .default := body | throwError "expected explicit payload binders"
          unless ← isDefEq actual t do throwError "payload binder type mismatch"
          types := types.push t
          body := inner
          patternType := result
        unless patternType.getAppFn == .bvar (i + types.size + 1) && patternType.getAppNumArgs == 1 do
          throwError "dependent payload pattern"
        let pattern := patternType.getAppArgs[0]!
        let .const ctor [] := pattern.getAppFn | throwError "expected nominal constructor"
        let some slot := records[base]!.fields.findIdx? (fun f => f.projection == ctor)
          | throwError "foreign payload constructor"
        let row := records[base+slot+1]!
        unless arms[slot]!.isNone && row.ctor == ctor && pattern.getAppNumArgs == row.fields.size do
          throwError "invalid or repeated payload pattern"
        let mut branchCtx := ctx
        if row.fields.isEmpty then
          unless types == #[mkConst ``Unit] do throwError "expected unit alternative"
          branchCtx := none :: ctx
        else
          unless types.size == row.fields.size do throwError "wrong payload arity"
          for j in [:types.size] do
            let field := row.fields[j]!
            unless pattern.getAppArgs[j]! == .bvar (types.size-1-j) && (← scalar types[j]!) == field.ty do
              throwError "wrong payload binder position or type"
            branchCtx := some (.field (base+slot+1) j (.local locals),field.ty) :: branchCtx
        let arm ← reify branchCtx (locals+1) (fuel-1) body returning calls expected
        arms := arms.set! slot (some arm)
        rest := next
      let mut tree := Tree.panic
      for i in [:arms.size] do
        let j := arms.size-1-i
        let some arm := arms[j]! | throwError "missing payload constructor"
        tree := .matchOption (.field base j subject) tree arm
      return tree
    if let .const discrName [] := discrType then
      if (← read).payloadEnums && (getStructureInfo? (← getEnv) discrName).isNone &&
          (← getConstInfo discrName) matches .inductInfo _ then
        if let .record id ← scalar discrType then
          let layout := (← getRecords)[id]!
          unless layout.variants.isEmpty do
            let .lam _ _ target .default := matcher.motive | throwError "expected explicit payload enum motive"
            unless !target.hasLooseBVar 0 && matcher.alts.size == layout.variants.size do
              throwError "expected nondependent exhaustive payload enum matcher"
            let subject ← expression ctx fuel matcher.discrs[0]! (some (.record id))
            unless isPlace subject && (← operandType ctx subject) == .record id do
              throwError "payload enum matcher subject must be a typed place"
            let mut rest := rest
            let mut arms : Array (Option Tree) := Array.replicate layout.variants.size none
            for i in [:matcher.alts.size] do
              let .forallE _ altType next _ := rest | throwError "missing payload enum alternative type"
              -- Peel the constructor field binders (or the unit thunk of a
              -- field-less constructor) from both the type and the arm.
              let mut altTy := altType
              let mut body := matcher.alts[i]!
              let mut binders : Array Expr := #[]
              while true do
                match altTy, body with
                | .forallE _ binderType patternType .default, .lam _ actualType inner .default =>
                  unless binderType == actualType do throwError "payload enum alternative binder mismatch"
                  binders := binders.push binderType
                  altTy := patternType
                  body := inner
                | _, _ => break
              let count := binders.size
              unless altTy.getAppFn == .bvar (i+1+count) && altTy.getAppNumArgs == 1 do
                throwError "unsupported dependent payload enum pattern"
              let pattern := altTy.getAppArgs[0]!
              let .const ctor [] := pattern.getAppFn | throwError "expected payload enum constructor pattern"
              let some tag := layout.variants.findIdx? (·.1 == ctor)
                | throwError "payload enum alternative constructor identity mismatch"
              unless arms[tag]!.isNone do throwError "duplicate payload enum alternative"
              let slots := layout.variants[tag]!.2
              let mut armCtx := ctx
              if slots.isEmpty then
                unless count == 1 && binders[0]! == mkConst ``Unit && pattern.getAppNumArgs == 0 do
                  throwError "expected unit thunk for field-less payload enum alternative"
                armCtx := none :: armCtx
              else
                unless count == slots.size && pattern.getAppNumArgs == count do
                  throwError "payload enum alternative field count mismatch"
                for j in [:count] do
                  unless pattern.getAppArgs[j]! == .bvar (count-1-j) do
                    throwError "unsupported nested payload enum pattern"
                  let slot := slots[j]!
                  let fieldTy := layout.fields[slot]!.ty
                  unless (← payloadFieldScalar binders[j]!) == fieldTy do
                    throwError "payload enum binder type mismatch"
                  armCtx := some (.field id slot subject, fieldTy) :: armCtx
              let branch ← reify armCtx locals (fuel-1) body returning calls expected
              arms := arms.set! tag (some branch)
              rest := next
            let mut tree : Option Tree := none
            for tag' in (List.range arms.size).reverse do
              let some arm := arms[tag']! | throwError "missing payload enum alternative"
              tree := match tree with
                | none => some arm
                | some others =>
                  if bound : tag' < 4294967296 then
                    some (.branch (.atom (.equal (.field id 0 subject) (.literal ⟨tag', bound⟩))) arm others)
                  else none
            let some chain := tree | throwError "payload enum tag out of range"
            return chain
    if (← read).privateEnumMatch then
      if let .enumeration id ← scalar discrType then
        let constructors := (← getEnums)[id]!.constructors
        let .lam _ _ target .default := matcher.motive | throwError "expected explicit fieldless enum motive"
        unless !target.hasLooseBVar 0 && matcher.alts.size == constructors.size do
          throwError "expected nondependent exhaustive fieldless enum matcher"
        let subject ← expression ctx fuel matcher.discrs[0]! (some (.enumeration id))
        unless (← operandType ctx subject) == .enumeration id do
          throwError "fieldless enum matcher subject type mismatch"
        let mut rest := rest
        let mut arms : Array (Option Tree) := Array.replicate constructors.size none
        for i in [:matcher.alts.size] do
          let .forallE _ altType next _ := rest | throwError "missing fieldless enum alternative type"
          let .forallE _ binderType patternType .default := altType
            | throwError "expected fieldless enum alternative thunk"
          let .lam _ actualType body .default := matcher.alts[i]!
            | throwError "expected explicit fieldless enum alternative"
          unless binderType == mkConst ``Unit && (← isDefEq actualType binderType) &&
              patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
            throwError "expected nondependent unit thunk for fieldless enum alternative"
          let .const ctor [] := patternType.getAppArgs[0]! | throwError "expected fieldless enum constructor pattern"
          let some slot := constructors.findIdx? (fun declared => declared.1 == ctor)
            | throwError "fieldless enum alternative constructor identity mismatch"
          unless arms[slot]!.isNone do throwError "duplicate fieldless enum alternative"
          -- Mask the implementation thunk. It carries no Rust value and
          -- allocates no local slot in any successor.
          let branch ← reify (none :: ctx) locals (fuel-1) body returning calls expected
          arms := arms.set! slot (some branch)
          rest := next
        let branches ← (constructors.toList.zip arms.toList).mapM fun ((_, tag), branch) =>
          match branch with
          | some body => pure (tag, body)
          | none => throwError "missing fieldless enum constructor alternative"
        return .matchEnum id subject branches
    let ty ← matcherScalar discrType
    let subject ← expression ctx fuel matcher.discrs[0]! (some ty)
    checkMatcherSubject ctx subject ty
    let mut rest := rest
    let mut cases : List (ScalarExpr × Tree) := []
    let mut fallback : Option Tree := none
    for i in [:matcher.alts.size] do
      let .forallE _ altType next _ := rest | throwError "missing matcher alternative type"
      let .forallE _ binderType patternType _ := altType | throwError "unsupported matcher alternative"
      let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit matcher alternative"
      unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
        throwError "unsupported dependent matcher pattern"
      let pattern := patternType.getAppArgs[0]!
      if i+1 == matcher.alts.size then
        unless (← isDefEq binderType discrType) do throwError "expected scalar fallback binder"
        unless pattern == .bvar 0 do throwError "expected exhaustive scalar fallback"
        fallback := some (← reify (some (subject,ty) :: ctx) locals (fuel-1) body returning calls expected)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk literal alternative"
        cases := cases ++ [(← AeneasScalarMatcher.patternLiteral ty pattern, ← reify (none :: ctx) locals (fuel-1) body returning calls expected)]
      rest := next
    let some result := fallback | throwError "missing scalar fallback"
    return cases.foldr (fun (tag, arm) next => .branch (.atom (.equal subject tag)) arm next) result
  -- `Ord::min`/`max` on u32 return the left operand when it is not past the right one: the
  -- default emitter prints `(a <= b ? a : b)` and `(a >= b ? a : b)`.
  if returning && (head e ``Aeneas.Std.core.cmp.impls.OrdU32.min 2 || head e ``Aeneas.Std.core.cmp.impls.OrdU32.max 2) then
    let x ← expression ctx (fuel-1) a[0]! (some .u32)
    let y ← expression ctx (fuel-1) a[1]! (some .u32)
    let test := if head e ``Aeneas.Std.core.cmp.impls.OrdU32.min 2 then ScalarExpr.lessEqual x y else .greaterEqual x y
    return .branch (.atom test) (.ret x) (.ret y)
  if (← read).signedRem && returning && head e ``Aeneas.Std.I32.checked_rem 2 then
    unless expected == some (.option .i32) do throwError "expected a signed remainder option"
    return .trySignedRem (← expression ctx fuel a[0]! (some .i32)) (← expression ctx fuel a[1]! (some .i32))
  -- Aeneas defines these pure predicates by testing the Option tag.
  -- Reuse the ordinary match tree and its kernel-checked source equation.
  let isSome := head e ``Aeneas.Std.core.option.Option.is_some 2
  if returning && (isSome || head e ``Aeneas.Std.core.option.Option.is_none 2) then
    let ty ← scalar (mkApp (mkConst ``Option [.zero]) a[0]!)
    unless expected == some .bool && (ty matches .option _) do
      throwError "expected a Boolean predicate on a scalar Option"
    let subject ← expression ctx fuel a[1]! (some ty)
    unless (← operandType ctx subject) == ty do throwError "option predicate subject type mismatch"
    return .matchOption subject (.ret (.boolean (!isSome))) (.ret (.boolean isSome))
  -- Option::unwrap / expect panic on None. In unwrap_or, the fallback
  -- operand is already evaluated in the caller and None binds no payload.
  let unwrapOr := returning && head e ``Aeneas.Std.core.option.Option.unwrap_or 3
  if unwrapOr || head e ``Aeneas.Std.core.option.Option.unwrap 2 ||
      head e ``Aeneas.Std.core.option.Option.expect 3 then
    let ty ← scalar (mkApp (mkConst ``Option [.zero]) a[0]!)
    let .option payload := ty | throwError "expected a scalar Option"
    unless expected.all (· == payload) do throwError "option unwrap result type mismatch"
    let subject ← expression ctx fuel a[1]! (some ty)
    unless (← operandType ctx subject) == ty do throwError "option unwrap subject type mismatch"
    let no ← if unwrapOr then do
      let fallback ← expression ctx fuel a[2]! (some payload)
      unless (← operandType ctx fallback) == payload do throwError "option fallback type mismatch"
      pure (Tree.ret fallback)
    else pure Tree.panic
    return .matchOption subject no (.ret (.local locals))
  -- `r.unwrap()` / `r.expect(..)` in tail position, and `Ok(r.unwrap_or(d))`.
  if let some (okT, errT, r) := resultUnwrapSubject? e then
    let resTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) okT errT)
    let subject ← expression ctx fuel r (some resTy)
    return .matchResult subject (.ret (.local locals)) .panic
  if head e ``Aeneas.Std.Result.ok 2 && head a[1]! ``Aeneas.Std.core.result.Result.unwrap_or 4 then
    let ua := a[1]!.getAppArgs
    let resTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) ua[0]! ua[1]!)
    let .result okTy _ := resTy | throwError "unsupported unwrap_or operand type"
    let subject ← expression ctx fuel ua[2]! (some resTy)
    let default ← expression (none :: ctx) fuel ua[3]! (some okTy)
    return .matchResult subject (.ret (.local locals)) (.ret default)
  -- Pure terminal u64 operations. Their source equations still check the exact Rust operands.
  if returning && !(← read).wordBits && expected == some .u64 then
    let op : Option (LongOp × Nat) :=
      if head e ``Aeneas.Std.core.num.U64.wrapping_mul 2 then some (.wrappingMul, 0) else
      if head e ``HXor.hXor 6 then some (.xor, 4) else
      none
    if let some (op, i) := op then
      if op = .xor then
        let u64 := mkConst ``Aeneas.Std.U64
        unless (← isDefEq a[0]! u64) && (← isDefEq a[1]! u64) && (← isDefEq a[2]! u64) do
          throwError "u64 xor type mismatch"
      let left ← expression ctx (fuel-1) a[i]! (some .u64)
      let right ← expression ctx (fuel-1) a[i+1]! (some .u64)
      unless (← operandType ctx left) == .u64 && (← operandType ctx right) == .u64 do
        throwError "u64 operation operand type mismatch"
      return .longArith op left right
  if returning then return .ret (← expression ctx fuel e expected)
  -- `Ord::clamp` on u32 asserts `low <= high`, then picks `low`, `high` or the value.
  if head e ``Aeneas.Std.core.cmp.impls.OrdU32.clamp 3 then
    let v ← expression ctx (fuel-1) a[0]! (some .u32)
    let low ← expression ctx (fuel-1) a[1]! (some .u32)
    let high ← expression ctx (fuel-1) a[2]! (some .u32)
    return .branch (.greater low high) .assertFail
      (.branch (.less v low) (.ret low) (.branch (.greater v high) (.ret high) (.ret v)))
  if head e ``Aeneas.Std.lift 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  if head e ``Aeneas.Std.Result.ok 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  -- A function whose body is a single `assert!` returns unit or fails.
  if head e ``Aeneas.Std.massert 2 then
    unless expected.all (· == .unit) do throwError "assertion result type mismatch"
    return ← branchPredicate Tree.branch ctx fuel a[0]! (.ret .unit) .assertFail true
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let alpha := if head e ``Bind.bind 6 then a[2]! else a[0]!
    -- `text.parse().unwrap_or(fallback)`, once the certifier has linked
    -- `str::parse` to the `AeneasParse` model: `let r ← from_str text;
    -- ok (unwrap_or r fallback)`.
    if (← read).vecMacro then
      let value := value.consumeMData
      let inner := if head value ``Aeneas.Std.lift 2 then value.getAppArgs[1]!.consumeMData else value
      -- `vec![a, b]`: `let y ← lift (to_slice (Array.make n [a, b])); ok (into_vec y)`.
      if head inner ``Aeneas.Std.Array.to_slice 3 then
        let arr := inner.getAppArgs[2]!.consumeMData
        unless head arr ``Aeneas.Std.Array.make 4 do throwError "expected an array literal"
        let some items := listLiteral? arr.getAppArgs[2]! | throwError "expected a list literal"
        let .lam _ _ body _ := continuationLambda alpha continuation | throwError "expected a vec! continuation"
        let body := body.consumeMData
        unless head body ``Aeneas.Std.Result.ok 2 do throwError "expected vec! to be returned"
        let into := body.getAppArgs[1]!.consumeMData
        unless head into ``Aeneas.Std.alloc.slice.Slice.into_vec 2 && into.getAppArgs[1]!.consumeMData == .bvar 0 do
          throwError "expected Slice::into_vec of the literal"
        unless expected == some (.vector .u32) do throwError "vec! result type mismatch"
        let values ← items.mapM fun item => expression ctx fuel item (some .u32)
        for v in values do
          unless (← operandType ctx v) == .u32 do throwError "vec! element type mismatch"
        return .vectorList .u32 values
      -- `vec![v; n]`: `let i ← lift (cast usize n); from_elem_global CloneU32 v i`.
      if head inner ``Aeneas.Std.UScalar.cast 3 then
        let .lam _ _ body _ := continuationLambda alpha continuation | throwError "expected a vec! continuation"
        let body := body.consumeMData
        unless head body ``Aeneas.Std.alloc.vec.from_elem_global 4 && body.getAppArgs[3]!.consumeMData == .bvar 0 &&
            body.getAppArgs[1]!.consumeMData == mkConst ``Aeneas.Std.core.clone.CloneU32 do
          throwError "expected from_elem_global of the cast count"
        let v := body.getAppArgs[2]!
        if v.hasLooseBVar 0 then throwError "vec! value must not read the count"
        unless expected == some (.vector .u32) do throwError "vec! result type mismatch"
        let value ← expression (none :: ctx) fuel v (some .u32)
        let count ← expression ctx fuel inner.getAppArgs[2]! (some .u32)
        unless (← operandType ctx value) == .u32 && (← operandType ctx count) == .u32 do
          throwError "vec! operand type mismatch"
        return .vectorRepeat .u32 value count
    if (← read).parseText then
      let value := value.consumeMData
      let signed? := if head value ``AeneasParse.fromStrU32 1 then some false
        else if head value ``AeneasParse.fromStrI32 1 then some true else none
      if let some sg := signed? then
        let ty : Scalar := if sg then .i32 else .u32
        let .lam _ _ body _ := continuationLambda alpha continuation | throwError "expected a parse continuation"
        let body := body.consumeMData
        unless head body ``Aeneas.Std.Result.ok 2 do throwError "expected parse().unwrap_or(..) to be returned"
        let unwrap := body.getAppArgs[1]!.consumeMData
        unless head unwrap ``Aeneas.Std.core.result.Result.unwrap_or 4 && unwrap.getAppArgs[2]!.consumeMData == .bvar 0 do
          throwError "expected parse().unwrap_or(..)"
        let fb := unwrap.getAppArgs[3]!
        if fb.hasLooseBVar 0 then throwError "parse fallback must not read the parse result"
        let text ← expression ctx fuel value.getAppArgs[0]! (some .str)
        let fallback ← expression (none :: ctx) fuel fb (some ty)
        unless (← operandType ctx text) == .str && (← operandType ctx fallback) == ty && expected == some ty do
          throwError "parse operand or result type mismatch"
        return .parseOr sg text fallback
    if calls then
      let mut inlinedValue := value.consumeMData
      let mut changed := false
      for _ in [:64] do
        let some next ← monomorphiseStep inlinedValue | break
        inlinedValue := next.consumeMData
        changed := true
      -- A nested bind comes from an inlined body: either this step's, or one
      -- left in a continuation by an earlier reassociation.
      if (changed || !(← get).inlined.isEmpty) && (head inlinedValue ``Bind.bind 6 || head inlinedValue ``Aeneas.Std.bind 4) then
        if let some flat := reassociateBind e inlinedValue then
          modify fun state => {state with reassociated := true}
          return ← reify ctx locals (fuel-1) flat returning calls expected
      -- An inlined body returning a value of a type the IR has no layout for
      -- (an instance of a generic struct) is substituted into the continuation,
      -- and reads of its fields reduce. The proof rewrites with bind_ok.
      if (changed || !(← get).inlined.isEmpty) && head inlinedValue ``Aeneas.Std.Result.ok 2 then
        let admitted ← try let _ ← scalar alpha; pure true catch _ => pure false
        unless admitted do
          let substituted := mkApp (continuationLambda alpha continuation) inlinedValue.getAppArgs[1]!
          modify fun state => {state with substitutedOk := true}
          return ← reify ctx locals (fuel-1) (reduceRecordProjections (← getEnv) substituted.headBeta)
            returning calls expected
    let .lam _ binderType body .default := continuationLambda alpha continuation | throwError "expected explicit scalar bind continuation"
    -- The `?` operator: `let cf ← branch r; match cf with | Continue v => A
    -- | Break residual => from_residual T (FromSame E) residual` is a match on
    -- `r` whose Err arm returns `Err(e)` unchanged.
    let branchValue := if (← read).taggedResults then value.consumeMData else value
    -- The scalar Result profile checks the immediate binder, both residual
    -- arguments and the selected From instance in wordTryContinuation below.
    if !(← read).scalarResults && head branchValue ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch 3 then
      let va := branchValue.getAppArgs
      let .result okTy errTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) va[0]! va[1]!)
        | throwError "unsupported ? operand type"
      let subject ← expression ctx fuel va[2]! (some (.result okTy errTy))
      unless (← operandType ctx subject) == .result okTy errTy do throwError "? operand type mismatch"
      -- The function's own result type: the Err arm returns Err(e) at that type.
      let some (.result outOk outErr) := expected | throwError "? requires a Result-returning body"
      unless outErr == errTy do throwError "? requires the same error type (From conversions are unsupported)"
      let some matcher ← matchMatcherApp? (if (← read).taggedResults then body.consumeMData else body)
        | throwError "expected ? ControlFlow match"
      unless matcher.numParams == 0 && matcher.numDiscrs == 1 && matcher.remaining.size == 0 &&
          matcher.alts.size == 2 && matcher.discrs[0]!.consumeMData == .bvar 0 do
        throwError "unsupported ? ControlFlow match shape"
      let info ← getConstInfo matcher.matcherName
      let .forallE _ _ (.forallE _ discrType rest _) _ := info.type | throwError "expected ? matcher alternatives"
      unless head discrType ``Aeneas.Std.core.ops.control_flow.ControlFlow 2 do
        throwError "expected ? ControlFlow subject"
      let cfArgs := discrType.getAppArgs
      let mut rest := rest
      let mut okArm : Option Tree := none
      let mut errArm : Option Tree := none
      for i in [:2] do
        let .forallE _ altType next _ := rest | throwError "missing ? alternative type"
        let .forallE _ _ patternType _ := altType | throwError "unsupported ? alternative"
        let .lam _ _ armBody .default := matcher.alts[i]! | throwError "expected explicit ? alternative"
        unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
          throwError "unsupported dependent ? pattern"
        let pattern := patternType.getAppArgs[0]!
        let patternFor := fun (ctor : Name) => mkApp3 (mkConst ctor [.zero,.zero]) cfArgs[0]! cfArgs[1]! (.bvar 0)
        if pattern == patternFor ``Aeneas.Std.core.ops.control_flow.ControlFlow.Continue && okArm.isNone then
          -- The Continue payload is the Ok value; the ControlFlow binder itself is not a local.
          okArm := some (← reify (some (.local locals, okTy) :: none :: ctx) (locals+1) (fuel-1)
            armBody returning calls expected)
        else if pattern == patternFor ``Aeneas.Std.core.ops.control_flow.ControlFlow.Break && errArm.isNone then
          let armBody := armBody.consumeMData
          unless head armBody ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual 5 do
            throwError "? Break arm must return from_residual"
          let ra := armBody.getAppArgs
          let sameFrom := mkApp (mkConst ``Aeneas.Std.core.convert.FromSame [.zero]) va[1]!
          unless ra[3]!.consumeMData == sameFrom && ra[4]!.consumeMData == .bvar 0 do
            throwError "? requires the reflexive From conversion"
          errArm := some (.ret (.resultErr outOk (.local locals)))
        else throwError "? match requires one Continue and one Break alternative"
        rest := next
      let (some okBranch, some errBranch) := (okArm, errArm) | throwError "? match requires both alternatives"
      return .matchResult subject okBranch errBranch
    -- `let x ← r.unwrap()` (or `expect`): the Ok arm runs the rest with the
    -- payload as `x`; the Err arm panics.
    if let some (okT, errT, r) := resultUnwrapSubject? value then
      let resTy ← scalar (mkApp2 (mkConst ``Aeneas.Std.core.result.Result [.zero,.zero]) okT errT)
      let .result okTy _ := resTy | throwError "unsupported unwrap operand type"
      let subject ← expression ctx fuel r (some resTy)
      return .matchResult subject
        (← reify (some (.local locals, okTy) :: ctx) (locals+1) (fuel-1) body returning calls expected) .panic
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation"
      return .bind .unit
        (← branchPredicate Tree.branch ctx fuel value.getAppArgs[0]! (.ret .unit) .assertFail true)
        (← reify (some (.local locals,.unit) :: ctx) (locals+1) (fuel-1) body false calls expected)
    unless ← isDefEq alpha binderType do throwError "functional bind signature mismatch"
    if (← read).scalarResults && head value.consumeMData ``Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch 3 then
      let some (.local index,.result .u32 .u32) :: outer := ctx
        | throwError "expected freshly bound word Result"
      let nested := expected == some (.result (.result .u32 .bool) .u32)
      let success : Scalar := if nested then .result .u32 .bool else .u32
      let converted := expected == some (.result .u32 (.record 0))
      unless index+1 == locals && (converted || expected == some (.result success .u32)) &&
          head e ``Aeneas.Std.bind 4 do throwError "expected direct word Result continuation"
      let (arm, converter) ← wordTryContinuation alpha a[1]! value body nested converted
      let next ← reify (some (.local locals,.u32) :: none :: none :: outer)
        (locals+1) (fuel-1) arm false calls expected
      let failure : Tree := match converter with
        | none => .ret (.resultErr success (.local locals))
        | some callee => .bind (.record 0) (.call callee [.local locals])
            (.ret (.resultErr .u32 (.local (locals+1))))
      return .matchResult (.local index) next failure
    let ty ← scalar alpha
    return .bind ty (← reify ctx locals (fuel-1) value false calls (some ty)) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body false calls expected)
  if (← read).signedRem && head e ``HMod.hMod 6 then
    let word := mkConst ``Aeneas.Std.I32
    let width := mkConst ``Aeneas.Std.IScalarTy.I32
    unless (← isDefEq a[0]! word) && (← isDefEq a[1]! word) &&
        (← isDefEq a[2]! (mkApp (mkConst ``Aeneas.Std.Result [.zero]) word)) &&
        a[3]! == mkApp (mkConst ``Aeneas.Std.instHModIScalarResult) width do
      throwError "expected the pinned signed i32 remainder instance"
    return .signedRem (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  -- A rejecting conversion can call a helper whose entire computation
  -- is a checked assertion. Keep the failure before constructing Err.
  if (← read).enumResults && head e ``Aeneas.Std.massert 2 then
    unless expected == some .unit do throwError "expected a unit assertion result"
    return ← branchPredicate Tree.branch ctx fuel a[0]! (.ret .unit) .assertFail true
  if (← read).wordBits && head e ``Aeneas.Std.HNeg.hNeg 4 then
    let width := mkConst ``Aeneas.Std.IScalarTy.I32
    let signed := mkConst ``Aeneas.Std.I32
    let result := mkApp (mkConst ``Aeneas.Std.Result [.zero])
      (mkApp (mkConst ``Aeneas.Std.IScalar) width)
    unless expected == some .i32 && a[0]! == signed && a[1]! == result &&
        a[2]! == mkApp (mkConst ``Aeneas.Std.instHNegIScalarResult) width do
      throwError "expected the pinned checked i32 negation instance"
    let operand ← expression ctx fuel a[3]! (some .i32)
    unless (← operandType ctx operand) == .i32 do throwError "expected an i32 negation operand"
    return .negate operand
  -- Aeneas exposes the expanded IScalar type for literals and binders.
  -- Require the pinned, fallible i32 instance in both spellings. Remainder
  -- stays on the separate path with the retained Rust overflow guard.
  if (← read).wordBits && expected == some .i32 &&
      (head e ``HAdd.hAdd 6 || head e ``HSub.hSub 6 ||
       head e ``HMul.hMul 6 || head e ``HDiv.hDiv 6) then
    let width := mkConst ``Aeneas.Std.IScalarTy.I32
    let expanded := mkApp (mkConst ``Aeneas.Std.IScalar) width
    let isWord := fun ty => ty == mkConst ``Aeneas.Std.I32 || ty == expanded
    let (inst, make) : Name × (ScalarExpr → ScalarExpr → Tree) :=
      if head e ``HAdd.hAdd 6 then (``Aeneas.Std.instHAddIScalarResult, Tree.add)
      else if head e ``HSub.hSub 6 then (``Aeneas.Std.instHSubIScalarResult, Tree.sub)
      else if head e ``HMul.hMul 6 then (``Aeneas.Std.instHMulIScalarResult, Tree.arithmetic .mul)
      else (``Aeneas.Std.instHDivIScalarResult, Tree.arithmetic .div)
    unless isWord a[0]! && isWord a[1]! &&
        a[2]! == mkApp (mkConst ``Aeneas.Std.Result [.zero]) expanded &&
        a[3]! == mkApp (mkConst inst) width do
      throwError "expected the pinned checked i32 arithmetic instance"
    let left ← expression ctx fuel a[4]! (some .i32)
    let right ← expression ctx fuel a[5]! (some .i32)
    unless (← operandType ctx left) == .i32 && (← operandType ctx right) == .i32 do
      throwError "wrong checked i32 arithmetic operand type"
    return make left right
  if (← read).wordBits && (head e ``HMul.hMul 6 || head e ``HDiv.hDiv 6 ||
      head e ``HMod.hMod 6) then
    let width := mkConst ``Aeneas.Std.UScalarTy.U32
    let u32 := mkConst ``Aeneas.Std.U32
    let expanded := mkApp (mkConst ``Aeneas.Std.UScalar) width
    let (op, inst) : ProductOp × Name :=
      if head e ``HMul.hMul 6 then (.mul, ``Aeneas.Std.instHMulUScalarResult)
      else if head e ``HDiv.hDiv 6 then (.div, ``Aeneas.Std.instHDivUScalarResult)
      else (.rem, ``Aeneas.Std.instHModUScalarResult)
    unless expected == some .u32 && a[0]! == u32 && (a[1]! == u32 || a[1]! == expanded) &&
        a[2]! == mkApp (mkConst ``Aeneas.Std.Result [.zero]) expanded &&
        a[3]! == mkApp (mkConst inst) width do
      throwError "expected an Aeneas checked u32 arithmetic instance"
    let left ← expression ctx fuel a[4]! (some .u32)
    let right ← expression ctx fuel a[5]! (some .u32)
    unless (← operandType ctx left) == .u32 && (← operandType ctx right) == .u32 do
      throwError "wrong checked u32 arithmetic operand type"
    return .arithmetic op left right
  if !(← read).wordBits then
    -- `x << y` and `x >> y` on `u32` by a `u32` count: they fail for a count of 32 or more.
    if head e ``HShiftLeft.hShiftLeft 6 || head e ``HShiftRight.hShiftRight 6 then
      if ← isDefEq a[0]! (mkConst ``Aeneas.Std.U64) then
        let width := mkConst ``Aeneas.Std.UScalarTy.U64
        let shl := head e ``HShiftLeft.hShiftLeft 6
        let signed := (← isDefEq a[1]! (mkConst ``Aeneas.Std.I32))
        let rhs := if signed then mkConst ``Aeneas.Std.IScalarTy.I32 else width
        let inst := match shl, signed with
          | true, false => ``Aeneas.Std.instHShiftLeftUScalarResult
          | false, false => ``Aeneas.Std.instHShiftRightUScalarResult
          | true, true => ``Aeneas.Std.instHShiftLeftUScalarIScalarResult
          | false, true => ``Aeneas.Std.instHShiftRightUScalarIScalarResult
        unless expected == some .u64 && (signed || (← isDefEq a[1]! (mkConst ``Aeneas.Std.U64))) &&
            a[2]! == mkApp (mkConst ``Aeneas.Std.Result [.zero]) (mkApp (mkConst ``Aeneas.Std.UScalar) width) &&
            a[3]! == mkApp2 (mkConst inst) width rhs do
          throwError "expected a checked u64 shift by a u64 count or i32 literal"
        let left ← expression ctx fuel a[4]! (some .u64)
        -- A defaulted nonnegative literal shifts by the same count as a u64.
        -- The generated source equality checks this normalization by reduction.
        let right ← if signed then do
          unless head a[5]! ``Aeneas.Std.I32.ofInt 2 do
            throwError "expected a non-negative i32 shift count literal"
          let n := a[5]!.getAppArgs[0]!
          let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
          let .lit (.natVal n) := n | throwError "expected a non-negative i32 shift count literal"
          if h : n < 64 then pure (.longLiteral ⟨n, by omega⟩) else throwError "i32 shift count literal out of range"
        else expression ctx fuel a[5]! (some .u64)
        unless (← operandType ctx left) == .u64 && (← operandType ctx right) == .u64 do
          throwError "wrong checked u64 shift operand type"
        return .longArith (.shift (if shl then .shl else .shr)) left right
      unless ← isDefEq a[0]! (mkConst ``Aeneas.Std.U32) do
        throwError "shifts are currently limited to u32 and u64"
      let left ← expression ctx fuel a[4]!
      -- A count is a `u32`, or a non-negative `i32` literal (`x << 16` is `x <<< 16#i32`).
      let right ← if ← isDefEq a[1]! (mkConst ``Aeneas.Std.U32) then expression ctx fuel a[5]!
        else if (← isDefEq a[1]! (mkConst ``Aeneas.Std.I32)) && head a[5]! ``Aeneas.Std.I32.ofInt 2 then do
          let n := a[5]!.getAppArgs[0]!
          let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
          let .lit (.natVal n) := n | throwError "expected a non-negative i32 shift count literal"
          if h : n < 32 then pure (.literal ⟨n, by omega⟩) else throwError "i32 shift count literal out of range"
        else throwError "shifts are currently limited to a u32 count or an i32 literal"
      return .shift (if head e ``HShiftLeft.hShiftLeft 6 then .shl else .shr) left right
  if (← read).wordBits && (head e ``HShiftLeft.hShiftLeft 6 || head e ``HShiftRight.hShiftRight 6) then
    let ty ← scalar a[0]!
    let i32Count := mkApp (mkConst ``Aeneas.Std.IScalar) (mkConst ``Aeneas.Std.IScalarTy.I32)
    let count ← if a[1]! == i32Count then pure Scalar.i32 else scalar a[1]!
    let signed := ty == .i32
    let signedCount := count == .i32
    let operandAlias := fun s : Bool => mkConst (if s then ``Aeneas.Std.I32 else ``Aeneas.Std.U32)
    let width := fun s : Bool => mkConst (if s then ``Aeneas.Std.IScalarTy.I32 else ``Aeneas.Std.UScalarTy.U32)
    let family := mkConst (if signed then ``Aeneas.Std.IScalar else ``Aeneas.Std.UScalar)
    unless expected == some ty && (signed || ty == .u32) && (signedCount || count == .u32) &&
        (a[0]! == operandAlias signed || (signed && a[0]! == i32Count && a[4]!.isBVar)) &&
        (a[1]! == operandAlias signedCount || a[1]! == i32Count ||
          a[1]! == mkApp (mkConst ``Aeneas.Std.UScalar) (width false)) &&
        a[2]! == mkApp (mkConst ``Aeneas.Std.Result [.zero]) (mkApp family (width signed)) do
      throwError "expected a checked i32 or u32 shift with a 32-bit count"
    let shl := head e ``HShiftLeft.hShiftLeft 6
    let inst := match shl, signed, signedCount with
      | true,  false, false => ``Aeneas.Std.instHShiftLeftUScalarResult
      | true,  false, true  => ``Aeneas.Std.instHShiftLeftUScalarIScalarResult
      | true,  true,  false => ``Aeneas.Std.instHShiftLeftIScalarUScalarResult
      | true,  true,  true  => ``Aeneas.Std.instHShiftLeftIScalarResult
      | false, false, false => ``Aeneas.Std.instHShiftRightUScalarResult
      | false, false, true  => ``Aeneas.Std.instHShiftRightUScalarIScalarResult
      | false, true,  false => ``Aeneas.Std.instHShiftRightIScalarUScalarResult
      | false, true,  true  => ``Aeneas.Std.instHShiftRightIScalarResult
    unless a[3]! == mkApp2 (mkConst inst) (width signed) (width signedCount) do
      throwError "expected an Aeneas checked shift instance"
    let left ← expression ctx fuel a[4]! (some ty)
    let right ← expression ctx fuel a[5]! (some count)
    unless (← operandType ctx left) == ty && (← operandType ctx right) == count do
      throwError "wrong checked shift operand type"
    return .shift (if shl then .shl else .shr) left right
  -- Checked `u8` `+ - * / %`.
  let byteOp? : Option ByteOp :=
    if head e ``HAdd.hAdd 6 then some .add else if head e ``HSub.hSub 6 then some .sub
    else if head e ``HMul.hMul 6 then some .mul else if head e ``HDiv.hDiv 6 then some .div
    else if head e ``HMod.hMod 6 then some .rem else none
  if let some op := byteOp? then
    if (← isDefEq a[0]! (mkConst ``Aeneas.Std.U8)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U8)) then
      let left ← expression ctx fuel a[4]! (some .u8)
      let right ← expression ctx fuel a[5]! (some .u8)
      unless (← operandType ctx left) == .u8 && (← operandType ctx right) == .u8 do
        throwError "checked u8 arithmetic operand type mismatch"
      return .byteArith op left right
  -- Checked `u64` `+ - *`.
  if head e ``HAdd.hAdd 6 || head e ``HSub.hSub 6 || head e ``HMul.hMul 6 then
    if (← isDefEq a[0]! (mkConst ``Aeneas.Std.U64)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U64)) then
      let left ← expression ctx fuel a[4]! (some .u64)
      let right ← expression ctx fuel a[5]! (some .u64)
      unless (← operandType ctx left) == .u64 && (← operandType ctx right) == .u64 do
        throwError "checked u64 arithmetic operand type mismatch"
      let op : LongOp := if head e ``HAdd.hAdd 6 then .add else if head e ``HSub.hSub 6 then .sub else .mul
      return .longArith op left right
  if head e ``HAdd.hAdd 6 || head e ``HSub.hSub 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked arithmetic is currently limited to u32"
    let left ← expression ctx fuel a[4]!
    let right ← expression ctx fuel a[5]!
    return if head e ``HAdd.hAdd 6 then .add left right else .sub left right
  -- Checked `u32` division and remainder (a zero divisor fails).
  if head e ``HDiv.hDiv 6 || head e ``HMod.hMod 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked division is currently limited to u32"
    let left ← expression ctx fuel a[4]!
    let right ← expression ctx fuel a[5]!
    return if head e ``HDiv.hDiv 6 then .div left right else .rem left right
  -- Checked `u32` multiplication (overflow fails).
  if head e ``HMul.hMul 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked multiplication is currently limited to u32"
    return .mul (← expression ctx fuel a[4]!) (← expression ctx fuel a[5]!)
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  if (← read).privateVectorIndex && head e ``Aeneas.Std.alloc.vec.Vec.index 6 then
    let usize := mkConst ``Aeneas.Std.Usize
    let pinnedInstance := mkApp (mkConst ``Aeneas.Std.core.slice.index.SliceIndexUsizeSlice [.zero]) a[0]!
    unless (← isDefEq a[1]! usize) && (← isDefEq a[2]! a[0]!) && a[3]! == pinnedInstance do
      throwError "functional Vec::index requires the pinned usize slice index instance"
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
    let .vector element := vectorType | throwError "expected typed functional Vec::index"
    unless expected == some (elementScalar element) do throwError "functional Vec::index result type mismatch"
    let vector ← expression ctx fuel a[4]! (some vectorType)
    let index ← if (← read).liveIndex && head a[5]! ``Aeneas.Std.Usize.ofNat 2 then do
      literalSubscript "vector" a[5]!
    else expression ctx fuel a[5]! (some .usize)
    unless (← operandType ctx vector) == vectorType && (← operandType ctx index) == .usize do
      throwError "functional Vec::index operand type mismatch"
    return .vectorIndex element vector index
  if let some remove := (← read).frontRemove then
    if head e remove 4 then
      -- Only the exact linked external definition can interpret this application.
      let .defnInfo linked ← getConstInfo remove
        | throwError "expected linked Vec::remove definition"
      let .lam _ _ (.lam _ _ model .default) .implicit := linked.value.consumeMData
        | throwError "unexpected Vec::remove binders"
      unless head model.consumeMData ``AeneasVectorRemove.removeOwned 1 &&
          model.consumeMData.getAppArgs[0]! == .bvar 1 &&
          a[1]! == mkConst ``Aeneas.Std.alloc.alloc.Global do
        throwError "unexpected Vec::remove linkage"
      unless head a[3]! ``Aeneas.Std.Usize.ofNat 2 do throwError "expected a literal usize removal"
      let index := a[3]!.getAppArgs[0]!
      let index := if head index ``OfNat.ofNat 3 then index.getAppArgs[1]! else index
      let .lit (.natVal 0) := index | throwError "expected remove at zero"
      let ty ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
      let .vector item := ty | throwError "expected Vec::remove input"
      let some (.record id) := expected | throwError "expected Vec::remove product"
      let some product := (← getRecords)[id]? | throwError "missing Vec::remove product"
      unless product.product && product.fields.toList.map (·.ty) == [elementScalar item, ty] do
        throwError "unexpected Vec::remove result"
      let v ← expression ctx fuel a[2]! (some ty)
      unless (← operandType ctx v) == ty do throwError "unexpected Vec::remove receiver"
      return .vectorRemoveFront item id v
  if (← read).vectorAppend && head e ``Aeneas.Std.alloc.vec.Vec.push 3 then
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
    let .vector element := vectorType | throwError "expected typed functional Vec::push"
    unless expected == some vectorType do throwError "functional Vec::push result type mismatch"
    let vector ← expression ctx fuel a[1]! (some vectorType)
    let value ← expression ctx fuel a[2]! (some (elementScalar element))
    unless (← operandType ctx vector) == vectorType && (← operandType ctx value) == elementScalar element do
      throwError "functional Vec::push operand type mismatch"
    return .vectorAppend element vector value
  if (← read).literalReplace && a.size == 3 then
    if let .const callee [] := e.getAppFn then
      if ← replacesText callee then
        let operand ← expression ctx fuel a[0]! (some .str)
        unless (operand matches .param 0) && (← operandType ctx operand) == .str &&
            expected == some .string do throwError "expected a shared str replacement receiver"
        let .strLiteral needle n ← textLiteral a[1]! (some .str) | throwError "expected a literal pattern"
        let .strLiteral value v ← textLiteral a[2]! (some .str) | throwError "expected a literal replacement"
        return .text (.replace needle n value v) operand
  -- `x.to_string()` of a `u32` or `i32`, once the linked blanket definition is
  -- unfolded: the decimal model at its pinned `Render` instance.
  if head e ``AeneasDecimal.toString 4 then
    let (signed, inst) ←
      if a[0]! == mkConst ``Aeneas.Std.U32 then pure (false, ``AeneasDecimal.renderU32)
      else if a[0]! == mkConst ``Aeneas.Std.I32 then pure (true, ``AeneasDecimal.renderI32)
      else throwError "to_string is modelled for u32 and i32 only"
    unless a[1]!.consumeMData == mkConst inst do throwError "unexpected to_string Render instance"
    let op := TextOp.decimal signed
    let operand ← expression ctx fuel a[3]! (some op.input)
    unless (← operandType ctx operand) == op.input && expected == some .string do
      throwError "to_string operand or result type mismatch"
    return .text op operand
  -- `format!`, once the certifier has renamed rustc's expansion to the
  -- `AeneasFormat` model: one `display` per argument, `arguments` applying the
  -- literal template to those texts, then `format` and `must_use` returning it.
  if (← read).formatText && head e ``AeneasFormat.display 4 then
    let ty ← scalar a[0]!
    let (op, inst) ← match ty with
      | .u32 => pure (TextOp.decimal false, ``AeneasFormat.renderU32)
      | .i32 => pure (TextOp.decimal true, ``AeneasFormat.renderI32)
      | .bool => pure (TextOp.boolText, ``AeneasFormat.renderBool)
      | .str => pure (TextOp.strText, ``AeneasFormat.renderStr)
      | _ => throwError "format! arguments are modelled for u32, i32, bool and &str only"
    unless a[1]!.consumeMData == mkConst inst do throwError "unexpected format! Render instance"
    let operand ← expression ctx fuel a[3]! (some op.input)
    unless (operand matches .param _) && (← operandType ctx operand) == op.input && expected == some .string do
      throwError "expected a format! argument that is a parameter"
    return .text op operand
  if (← read).formatText && head e ``AeneasFormat.arguments 4 then
    unless expected == some .string do throwError "format! arguments must be text"
    let elements (array : Expr) : ExportM (List Expr) := do
      unless head array ``Aeneas.Std.Array.make 4 do throwError "expected a literal format! array"
      let mut rest := array.getAppArgs[2]!.consumeMData
      let mut out := []
      for _ in [:256] do
        if head rest ``List.nil 1 then return out
        unless head rest ``List.cons 3 do throwError "expected a literal format! list"
        out := out ++ [rest.getAppArgs[1]!]
        rest := rest.getAppArgs[2]!.consumeMData
      throwError "format! array too long"
    let mut template := []
    for byte in ← elements a[2]! do
      let .byteLiteral b ← expression ctx fuel byte (some .u8) | throwError "expected a literal format! template byte"
      template := template ++ [b.val]
    let mut texts := []
    for arg in ← elements a[3]! do
      let text ← expression ctx fuel arg (some .string)
      unless (text matches .local _) && (← operandType ctx text) == .string do
        throwError "expected format! arguments bound as displayed text"
      texts := texts ++ [text]
    return .format template texts
  -- `String` edits, once the certifier has linked them to `AeneasMutString`.
  if (← read).mutString && (head e ``AeneasMutString.clear 1 || head e ``AeneasMutString.pushStr 2 ||
      head e ``AeneasMutString.push 2) then
    let target ← expression ctx fuel a[0]! (some .string)
    unless expected == some .string && (← operandType ctx target) == .string do
      throwError "expected a String edit of a String"
    if head e ``AeneasMutString.clear 1 then return .stringEdit .clear target target
    if head e ``AeneasMutString.pushStr 2 then
      let operand ← expression ctx fuel a[1]! (some .str)
      unless (← operandType ctx operand) == .str do throwError "expected push_str of a &str"
      return .stringEdit .pushStr target operand
    let some c ← getCharValue? a[1]!.consumeMData | throwError "expected push of a literal char"
    return .stringEdit (.pushChar c) target target
  -- `s.clone()` is `s`; `&*s` borrows its text.
  if (← read).mutString && head e ``AeneasMutString.clone 1 then
    let value ← expression ctx fuel a[0]! (some .string)
    unless expected == some .string && (← operandType ctx value) == .string do
      throwError "expected a String clone"
    return .ret value
  if (← read).mutString && head e ``AeneasMutString.deref 1 then
    let value ← expression ctx fuel a[0]! (some .string)
    unless expected == some .str && (← operandType ctx value) == .string do
      throwError "expected a String borrowed as &str"
    return .text .asStr value
  if (← read).formatText && (head e ``AeneasFormat.format 1 || head e ``AeneasFormat.mustUse 2) then
    let value ← expression ctx fuel a[a.size - 1]! (some .string)
    unless expected == some .string && (value matches .local _) && (← operandType ctx value) == .string do
      throwError "expected format! text to be returned unchanged"
    return .ret value
  if (← read).borrowedText && a.size == 1 then
    if let .const callee [] := e.getAppFn then
      if let some op ← borrowedTextCall callee then
        let operand ← expression ctx fuel a[0]! (some op.input)
        unless (← operandType ctx operand) == op.input && expected == some op.result do
          throwError "functional borrowed text operation type mismatch"
        return .text op operand
  if (← read).textMaps then
    if let .const callee _ := e.getAppFn then
      if let some t ← mapStepWith ctx fuel callee a expected then return t
  if calls then
    let (key, ty, operands) ← match e.getAppFn with
      | .const callee [] => pure (callee.toString, (← getConstInfo callee).type, a)
      | _ => do
        if (← read).closedInstances then instanceCall e
        else
          if (← read).borrowedText || (← read).privateVectorLength then
            if let .const called _ := e.getAppFn then
              throwError "expected monomorphic direct functional call: {called}"
          throwError "expected monomorphic direct functional call"
    let mut signature := ty
    let mut arguments := []
    for arg in operands do
      let .forallE _ ty rest .default := signature | throwError "functional call signature mismatch: {key}"
      arguments := arguments ++ [← expression ctx fuel arg (some (← scalar ty))]
      signature := rest.instantiate1 arg
    return .call key arguments
  throwError "unsupported functional operation/effect: {e}"
private def elementTerm : VectorElement → String
  | .words => ".words" | .flags => ".flags"
  | .i32 => ".i32" | .f64 => ".f64"
  | .u32 => ".u32" | .u8 => ".u8" | .bool => ".bool" | .string => ".string"
  | .record id => s!"(.record {id})"
private def typeTerm : Scalar → String
  | .i32 => ".i32" | .f64 => ".f64"
  | .unit => ".unit" | .u8 => ".u8" | .u32 => ".u32" | .usize => ".usize" | .bytes => ".bytes"
  | .bool => ".bool" | .str => ".str" | .string => ".string" | .record id => s!"(.record {id})"
  | .vector element => s!"(.vector {elementTerm element})"
  | .enumeration id => s!"(.enumeration {id})"
  | .optionalU32 => ".optionalU32"
  | .optionalRecord id => s!"(.optionalRecord {id})"
  | .enumResult id => s!"(.enumResult {id})"
  | .option payload => s!"(.option {typeTerm payload})"
  | .result ok err => s!"(.result {typeTerm ok} {typeTerm err})"
  | .u64 => ".u64"
  | .textMap => ".textMap"

private partial def optionalFieldTerm : OptionalField → String
  | .u32 => ".u32" | .u8 => ".u8" | .bool => ".bool" | .string => ".string"
  | .record id fields => s!"(.record {id} [" ++ String.intercalate "," (fields.map optionalFieldTerm) ++ "])"
  | .vector element item => s!"(.vector {elementTerm element} {optionalFieldTerm item})"

private def optionalFieldsTerm (fields : List OptionalField) : String :=
  "[" ++ String.intercalate "," (fields.map optionalFieldTerm) ++ "]"

private def stringTerm (value : String) : String :=
  "(String.ofList [" ++ String.intercalate "," (value.toList.map (fun c => s!"Char.ofNat {c.toNat}")) ++ "])"

private def compactLiteral (text : String) : Bool :=
  text.toByteArray.size > 256 && text.toList.all (fun character =>
    character == '\n' || character == '\t' || (32 ≤ character.toNat && character.toNat ≤ 126))

private def quotedLiteral (text : String) : String :=
  "(" ++ (Json.str text).compress ++ ")"

private def strLiteralArguments (text : String) : String :=
  -- The compact literal avoids re-elaborating a long Char list during source
  -- simplification. Other characters keep the exact explicit encoding.
  let term := if compactLiteral text then quotedLiteral text else stringTerm text
  term ++ " (by rw [Aeneas.Std.U32.max_eq]; decide +kernel)"

private def termExpr : ScalarExpr → String
  | .unit => ".unit"
  | .vectorEmpty element => s!"(.vectorEmpty {elementTerm element})"
  | .enumLiteral id tag => s!"(.enumLiteral {id} ⟨{tag.val}, by decide⟩)"
  | .enumTag id value => s!"(.enumTag {id} {termExpr value})"
  | .optionalU32None => ".optionalU32None"
  | .optionalU32Some value => s!"(.optionalU32Some {termExpr value})"
  | .optionalRecordNone id => s!"(.optionalRecordNone {id})"
  | .optionalRecordSome id fields value =>
    s!"(.optionalRecordSome {id} {optionalFieldsTerm fields} {termExpr value})"
  | .param i => s!"(.param {i})"
  | .local i => s!"(.local {i})"
  | .literal v => s!"(.literal ⟨{v.val}, by decide⟩)"
  | .word op a b =>
    let opName := match op with | .and => "and" | .or => "or" | .xor => "xor"
    s!"(.word .{opName} {termExpr a} {termExpr b})"
  | .checked op a b =>
    let opName := match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
    s!"(.checked .{opName} {termExpr a} {termExpr b})"
  | .wrap op a b =>
    let opName := match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .shl => "shl" | .shr => "shr"
    s!"(.wrap .{opName} {termExpr a} {termExpr b})"
  | .complement a => s!"(.complement {termExpr a})"
  | .signedLiteral n _ => s!"(.signedLiteral ({n}) (by decide))"
  | .byteLiteral v => s!"(.byteLiteral ⟨{v.val}, by decide⟩)"
  | .cast target value => s!"(.cast {typeTerm target} {termExpr value})"
  | .narrowLong target value => s!"(.narrowLong {typeTerm target} {termExpr value})"
  | .byteSliceLength slice => s!"(.byteSliceLength {termExpr slice})"
  | .vectorLength element vector => s!"(.vectorLength {elementTerm element} {termExpr vector})"
  | .enumResultOk id value => s!"(.enumResultOk {id} {termExpr value})"
  | .enumResultErr id => s!"(.enumResultErr {id})"
  | .strLiteral text _ => "(.strLiteral " ++ strLiteralArguments text ++ ")"
  | .boolean b => s!"(.boolean {b})"
  | .equal a b => s!"(.equal {termExpr a} {termExpr b})"
  | .different a b => s!"(.different {termExpr a} {termExpr b})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"
  | .lessEqual a b => s!"(.lessEqual {termExpr a} {termExpr b})"
  | .greaterEqual a b => s!"(.greaterEqual {termExpr a} {termExpr b})"
  | .not a => s!"(.not {termExpr a})"
  | .record id fields => s!"(.record {id} [" ++ String.intercalate "," (fields.map termExpr) ++ "])"
  | .field id index base => s!"(.field {id} {index} {termExpr base})"
  | .none payload => s!"(.none {typeTerm payload})"
  | .some value => s!"(.some {termExpr value})"
  | .resultOk err value => s!"(.resultOk {typeTerm err} {termExpr value})"
  | .resultErr ok value => s!"(.resultErr {typeTerm ok} {termExpr value})"
  | .longLiteral v => s!"(.longLiteral ⟨{v.val}, by decide⟩)"
  | .longCmp op a b =>
    s!"(.longCmp .{match op with | .lt => "lt" | .gt => "gt" | .le => "le" | .ge => "ge"} {termExpr a} {termExpr b})"

private def textOpTerm : TextOp → String
  | .isEmpty => ".isEmpty"
  | .replace needle _ value _ =>
    "(.replace " ++ strLiteralArguments needle ++ " " ++ strLiteralArguments value ++ ")"
  | .toOwned => ".toOwned"
  | .asStr => ".asStr"
  | .trim => ".trim"
  | .decimal signed => s!"(.decimal {signed})"
  | .boolText => ".boolText"
  | .strText => ".strText"

private def termCondition : Condition → String
  | .atom a => s!"(.atom {termExpr a})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"

mutual
private def term : Tree → String
  | .ret a => s!"(.ret {termExpr a})"
  | .arithmetic op a b =>
    s!"(.arithmetic .{op.tag} {termExpr a} {termExpr b})"
  | .negate a => s!"(.negate {termExpr a})"
  | .shift op a b =>
    let tag := match op with | .shl => "shl" | .shr => "shr"
    s!"(.shift .{tag} {termExpr a} {termExpr b})"
  | .add a b => s!"(.add {termExpr a} {termExpr b})"
  | .signedRem a b => s!"(.signedRem {termExpr a} {termExpr b})"
  | .trySignedRem a b => s!"(.trySignedRem {termExpr a} {termExpr b})"
  | .sub a b => s!"(.sub {termExpr a} {termExpr b})"
  | .div a b => s!"(.div {termExpr a} {termExpr b})"
  | .rem a b => s!"(.rem {termExpr a} {termExpr b})"
  | .mul a b => s!"(.mul {termExpr a} {termExpr b})"
  | .vectorIndex element vector index =>
    s!"(.vectorIndex {elementTerm element} {termExpr vector} {termExpr index})"
  | .vectorRemoveFront element id vector =>
    s!"(.vectorRemoveFront {elementTerm element} {id} {termExpr vector})"
  | .vectorAppend element vector value =>
    s!"(.vectorAppend {elementTerm element} {termExpr vector} {termExpr value})"
  | .text op operand => s!"(.text {textOpTerm op} {termExpr operand})"
  | .wordArrayGet values index =>
    "(.wordArrayGet [" ++ String.intercalate "," (values.map termExpr) ++ s!"] {termExpr index})"
  | .byteSliceGet slice index => s!"(.byteSliceGet {termExpr slice} {termExpr index})"
  | .branch c y n => s!"(.branch {termCondition c} {term y} {term n})"
  | .matchEnum id subject arms =>
    s!"(.matchEnum {id} {termExpr subject} [" ++ String.intercalate "," (termEnumArms arms) ++ "])"
  | .matchEnumResult id tags subject ok err =>
    s!"(.matchEnumResult {id} {repr tags} {termExpr subject} {term ok} {term err})"
  | .matchOptionalU32 subject present absent =>
    s!"(.matchOptionalU32 {termExpr subject} {term present} {term absent})"
  | .matchOptionalRecord id fields subject present absent =>
    s!"(.matchOptionalRecord {id} {optionalFieldsTerm fields} {termExpr subject} {term present} {term absent})"
  | .bind ty value body => s!"(.bind {typeTerm ty} {term value} {term body})"
  | .panic => ".panic"
  | .assertFail => ".assertFail"
  | .call callee arguments => s!"(.call {reprStr callee} [" ++ String.intercalate "," (arguments.map termExpr) ++ "])"
  | .loop result states initial body => s!"(.loop {typeTerm result} [" ++
      String.intercalate "," (states.map typeTerm) ++ "] [" ++
      String.intercalate "," (initial.map termExpr) ++ "] " ++ termStep body ++ ")"
  | .matchOption subject no yes => s!"(.matchOption {termExpr subject} {term no} {term yes})"
  | .matchResult subject ok err => s!"(.matchResult {termExpr subject} {term ok} {term err})"
  | .byteArith op a b =>
    s!"(.byteArith .{match op with | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"} {termExpr a} {termExpr b})"
  | .longArith op a b =>
    let operation := match op with
      | .add => ".add"
      | .sub => ".sub"
      | .mul => ".mul"
      | .shift d => s!"(.shift .{d.tag})"
      | .wrappingMul => ".wrappingMul"
      | .xor => ".xor"
    s!"(.longArith {operation} {termExpr a} {termExpr b})"
  | .mapContains m k => s!"(.mapContains {termExpr m} {termExpr k})"
  | .mapLen m => s!"(.mapLen {termExpr m})"
  | .mapInsert product m k v => s!"(.mapInsert {product} {termExpr m} {termExpr k} {termExpr v})"
  | .mapNew => ".mapNew"
  | .format template args => s!"(.format {template} [" ++ String.intercalate "," (args.map termExpr) ++ "])"
  | .parseOr sg text fb => s!"(.parseOr {sg} {termExpr text} {termExpr fb})"
  | .vectorList element values => s!"(.vectorList {elementTerm element} [" ++ String.intercalate "," (values.map termExpr) ++ "])"
  | .vectorRepeat element value count => s!"(.vectorRepeat {elementTerm element} {termExpr value} {termExpr count})"
  | .stringEdit op target operand =>
    let edit := match op with
      | .clear => ".clear"
      | .pushStr => ".pushStr"
      | .pushChar c => s!"(.pushChar (Char.ofNat {c.toNat}))"
    s!"(.stringEdit {edit} {termExpr target} {termExpr operand})"
private def termStep : LoopStep → String
  | .cont values => "(.cont [" ++ String.intercalate "," (values.map termExpr) ++ "])"
  | .done value => "(.done " ++ termExpr value ++ ")"
  | .branch c yes no => s!"(.branch {termCondition c} {termStep yes} {termStep no})"
  | .matchOptionalRecord id fields subject present absent =>
    s!"(.matchOptionalRecord {id} {optionalFieldsTerm fields} {termExpr subject} {termStep present} {termStep absent})"
  | .bind ty value body => s!"(.bind {typeTerm ty} {term value} {termStep body})"
  | .panic => ".panic"
  | .assertFail => ".assertFail"
private def termEnumArms : List (Nat × Tree) → List String
  | [] => []
  | (tag, arm) :: rest => s!"({tag}, {term arm})" :: termEnumArms rest
end

private partial def typeName (records : Array RecordInfo) : Scalar → String
  | .i32 => "I32" | .f64 => "UInt64"
  | .unit => "Unit" | .u8 => "U8" | .u32 => "U32" | .usize => "Usize" | .bytes => "(Slice U8)" | .bool => "Bool"
  | .str => "Aeneas.Std.Str" | .string => "_root_.String"
  | .enumeration id => s!"EnumType{id}"
  | .optionalU32 => "(Option U32)"
  | .optionalRecord id => "(Option " ++ typeName records (.record id) ++ ")"
  | .enumResult id => s!"(Aeneas.Std.core.result.Result EnumType{id} Unit)"
  | .vector element => "(Aeneas.Std.alloc.vec.Vec " ++ typeName records (elementScalar element) ++ ")"
  | .record id =>
    let record := records[id]!
    if record.product then "(" ++ typeName records record.fields[0]!.ty ++ " × " ++ typeName records record.fields[1]!.ty ++ ")"
    else "_root_." ++ record.declName.toString
  | .option payload => "(Option " ++ typeName records payload ++ ")"
  | .result ok err => "(Aeneas.Std.core.result.Result " ++ typeName records ok ++ " " ++ typeName records err ++ ")"
  | .u64 => "U64"
  | .textMap => "(AeneasTextMap.Map _root_.String U32)"
private def elementValueCtor : VectorElement → String
  | .words => "(encodeVector .u32 Value.uint)"
  | .flags => "(encodeVector .bool Value.boolean)"
  | .i32 => "Value.signed" | .f64 => "Value.floatBits"
  | .u32 => "Value.uint" | .u8 => "Value.byte" | .bool => "Value.boolean" | .string => "Value.string"
  | .record id => s!"encodeRecord{id}"
private def valueCtor : Scalar → String
  | .i32 => "Value.signed" | .f64 => "Value.floatBits"
  | .unit => "Value.unit" | .u8 => "Value.byte" | .u32 => "Value.uint" | .usize => "Value.usize"
  | .bytes => "Value.bytes" | .str => "Value.str" | .bool => "Value.boolean" | .string => "Value.string"
  | .record id => s!"encodeRecord{id}"
  | .vector element => "(encodeVector " ++ elementTerm element ++ " " ++ elementValueCtor element ++ ")"
  | .enumeration id => s!"encodeEnum{id}"
  | .optionalU32 => "Value.optionalU32"
  | .optionalRecord id => s!"encodeOptionRecord{id}"
  | .enumResult id => s!"encodeEnumResult{id}"
  | .option payload => "(encodeOption " ++ valueCtor payload ++ ")"
  | .result ok err => "(encodeResult " ++ valueCtor ok ++ " " ++ valueCtor err ++ ")"
  | .u64 => "Value.long"
  | .textMap => "Value.textMap"
private partial def declaration (e t : Expr) (params : List Scalar := []) (calls := false) : ExportM (List Scalar × Scalar × Tree) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ signatureTy rest .default =>
      unless ← isDefEq ty signatureTy do throwError "source parameter signature mismatch"
      declaration body rest (params ++ [← scalar signatureTy]) calls
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      let resultType ← scalar result.getAppArgs[0]!
      return (params, resultType, ← reify ((params.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse 0 64 body false calls (some resultType))
mutual
private def callees : Tree → List String
  | .call callee _ => [callee]
  | .branch _ yes no | .matchEnumResult _ _ _ yes no
  | .matchOptionalRecord _ _ _ yes no | .matchOptionalU32 _ yes no =>
    callees yes ++ callees no
  | .matchEnum _ _ arms => enumArmCallees arms
  | .bind _ value body => callees value ++ callees body
  | .loop _ _ _ body => stepCallees body
  | .matchOption _ no yes | .matchResult _ no yes => callees no ++ callees yes
  | _ => []

private def stepCallees : LoopStep → List String
  | .branch _ yes no | .matchOptionalRecord _ _ _ yes no => stepCallees yes ++ stepCallees no
  | .bind _ value body => callees value ++ stepCallees body
  | _ => []
private def enumArmCallees : List (Nat × Tree) → List String
  | [] => []
  | (_, arm) :: rest => callees arm ++ enumArmCallees rest
end

mutual
private def hasLoop : Tree → Bool
  | .loop .. => true
  | .branch _ yes no | .matchEnumResult _ _ _ yes no
  | .matchOptionalRecord _ _ _ yes no | .matchOptionalU32 _ yes no =>
    hasLoop yes || hasLoop no
  | .matchEnum _ _ arms => enumArmsHaveLoop arms
  | .bind _ value body => hasLoop value || hasLoop body
  | .matchOption _ no yes | .matchResult _ no yes => hasLoop no || hasLoop yes
  | _ => false
private def enumArmsHaveLoop : List (Nat × Tree) → Bool
  | [] => false
  | (_, arm) :: rest => hasLoop arm || enumArmsHaveLoop rest
end

private def hasOptionMatch : Tree → Bool
  | .matchOption .. => true
  | .branch _ yes no | .matchResult _ yes no => hasOptionMatch yes || hasOptionMatch no
  | .bind _ value body => hasOptionMatch value || hasOptionMatch body
  | _ => false
private def isOption : Scalar → Bool | .option _ => true | _ => false
private def hasResultMatch : Tree → Bool
  | .matchResult .. => true
  | .branch _ yes no | .matchOption _ yes no => hasResultMatch yes || hasResultMatch no
  | .bind _ value body => hasResultMatch value || hasResultMatch body
  | _ => false
private def isResult : Scalar → Bool | .result .. => true | _ => false

-- Read an actual kernel theorem's right-hand side; validate that its left-hand
-- side is this declaration applied to all binders in signature order.
private partial def equationBody (callee : Name) (type : Expr) (depth := 0) (levels : List Level := []) : MetaM Expr := do
  match type.consumeMData with
  | .forallE binder ty rest info => return .lam binder ty (← equationBody callee rest (depth+1) levels) info
  | eq =>
      unless head eq ``Eq 3 do throwError "expected source unfolding equality"
      let lhs := eq.getAppArgs[1]!
      unless lhs.getAppFn == mkConst callee levels && lhs.getAppArgs.toList == (List.range depth).reverse.map Expr.bvar do
        throwError "unfolding equation does not preserve source signature positions"
      return eq.getAppArgs[2]!

-- Resolve only a local helper's checked unfolding equation. The dictionary,
-- the constructor and both projections have to belong to this instantiation.
private structure CopyPermutation where
  equation : Name
  instantiated : Expr
  projection : Expr → MetaM Nat
  left : Nat
  right : Nat

private def copyPermutation (owner expected : Name) (ty product call : Expr)
    (reverseInput : Bool) (refuse : String) : MetaM CopyPermutation := do
  let env ← getEnv
  let here := fun n : Name => validName n.toString && ((env.getModuleIdxFor? n).bind fun i =>
    env.header.moduleNames[i.toNat]?) == some owner
  let .const record [.zero] := product.getAppFn | throwError refuse
  unless here record && product.getAppArgs.toList == [ty] &&
      (getStructureInfo? env record).isSome do throwError refuse
  let .const helper [.zero] := call.getAppFn | throwError refuse
  let #[arg, dict, input] := call.getAppArgs | throwError refuse
  unless arg == ty && dict == mkConst expected && here helper do throwError refuse
  let .const ctor [.zero] := input.getAppFn | throwError refuse
  let .ctorInfo ci ← getConstInfo ctor | throwError refuse
  unless ci.induct == record && ci.numParams == 1 && ci.numFields == 2 &&
      (input.getAppArgs.toList == [ty, mkBVar 1, mkBVar 0] ||
        (reverseInput && input.getAppArgs.toList == [ty, mkBVar 0, mkBVar 1])) do throwError refuse
  let getField : Expr → MetaM Nat := fun p => do
    let .const fieldName [.zero] := p.getAppFn | throwError refuse
    let some projection := env.getProjectionFnInfo? fieldName | throwError refuse
    unless here fieldName && projection.ctorName == ctor && projection.numParams == 1 &&
        projection.i < 2 && p.getAppArgs.toList == [ty, mkBVar 0] do throwError refuse
    pure projection.i
  let .defnInfo info ← getConstInfo helper | throwError refuse
  let some eqn ← getUnfoldEqnFor? helper (nonRec := true) | throwError refuse
  let law ← getConstInfo eqn
  unless info.levelParams.length == 1 && law.levelParams.length == 1 &&
      validName eqn.toString do throwError refuse
  let fn ← equationBody helper (law.type.instantiateLevelParams law.levelParams [.zero]) 0 [.zero]
  unless ← isDefEq (← inferType fn) (info.type.instantiateLevelParams info.levelParams [.zero]) do
    throwError refuse
  let .lam _ sort rest .implicit := fn.consumeMData | throwError refuse
  let .lam _ copyTy _ .default := rest.consumeMData | throwError refuse
  unless sort == mkSort (.succ .zero) &&
      copyTy == mkApp (mkConst ``Aeneas.Std.core.marker.Copy [.zero]) (mkBVar 0) do throwError refuse
  let .lam _ param value .default := (mkApp2 fn ty dict).headBeta.consumeMData | throwError refuse
  unless param == product && head value ``Aeneas.Std.Result.ok 2 &&
      value.getAppArgs[0]! == product do throwError refuse
  let built := value.getAppArgs[1]!
  let #[payload, first, second] := built.getAppArgs | throwError refuse
  unless built.getAppFn == input.getAppFn && payload == ty do throwError refuse
  let l ← getField first
  let r ← getField second
  unless l != r do throwError refuse
  return ⟨eqn, built.instantiate1 input, getField, l, r⟩

-- A closed scalar projection through one local Copy helper. A fresh
-- homogeneous two-field value is reconstructed from the wrapper arguments.
-- Neither the record nor its dictionary crosses the public boundary.
private def copyProjection (owner : Name) (wrapper : Expr) : MetaM (Expr × Name) := do
  let refuse := "expected a closed projection through a local scalar Copy product"
  let .lam x ty tail .default := wrapper.consumeMData | throwError refuse
  let .lam y ty' expr .default := tail.consumeMData | throwError refuse
  unless ty == ty' do throwError refuse
  let expected ← if ty == mkConst ``Aeneas.Std.U32 then pure ``Aeneas.Std.core.marker.CopyU32
    else if ty == mkConst ``Bool then pure ``Aeneas.Std.core.marker.CopyBool
    else throwError refuse
  let e := expr.consumeMData
  unless head e ``Aeneas.Std.bind 4 do throwError refuse
  let #[product, result, call, cont] := e.getAppArgs | throwError refuse
  unless result == ty do throwError refuse
  let plan ← copyPermutation owner expected ty product call false refuse
  let .lam _ binderTy body .default := cont.consumeMData | throwError refuse
  unless binderTy == product && head body ``Aeneas.Std.Result.ok 2 &&
      body.getAppArgs[0]! == ty do throwError refuse
  let index ← plan.projection body.getAppArgs[1]!
  let selected := if index == 0 then plan.left else plan.right
  let out := mkApp2 body.getAppFn ty (mkBVar (1 - selected))
  let reduced := Expr.lam x ty (.lam y ty out .default) .default
  -- Reduce with the helper's checked unfolding equation. The imported
  -- definition itself may be opaque at the current transparency setting.
  let instantiated := plan.instantiated
  let observed := Expr.lam x ty (.lam y ty (mkApp cont instantiated).headBeta .default) .default
  unless ← isDefEq observed reduced do throwError refuse
  return (reduced, plan.equation)

-- Select the proof rule from the kernel signature before reading the tree.
-- Once selected, a malformed product must fail its own checker.
private inductive CopyShape where
  | signedRecord
  | projection
  | other
  deriving BEq

private def copyShape (body : Expr) : CopyShape := Id.run do
  let .lam _ ty tail .default := body.consumeMData | return .other
  let .lam _ ty' value .default := tail.consumeMData | return .other
  if ty != ty' then return .other
  if ty == mkConst ``Aeneas.Std.I32 then return .signedRecord
  let e := value.consumeMData
  unless head e ``Aeneas.Std.bind 4 do return .other
  let product := e.getAppArgs[0]!
  if product.getAppArgs == #[ty] then return .projection
  return .other

-- A direct return differs from a scalar projection. Retain both field
-- labels and compose the input and output permutations before emission.
private def signedCopyRecord (owner : Name) (wrapper : Expr) (id : Nat) : MetaM (RecordInfo × Tree × Name) := do
  let refuse := "expected a fresh two-field i32 record from a local Copy helper"
  let .lam _ ty tail .default := wrapper.consumeMData | throwError refuse
  let .lam _ ty' expr .default := tail.consumeMData | throwError refuse
  unless ty == mkConst ``Aeneas.Std.I32 && ty' == ty do throwError refuse
  let call := expr.consumeMData
  let #[_, _, input] := call.getAppArgs | throwError refuse
  let .const ctor [.zero] := input.getAppFn | throwError refuse
  let .ctorInfo info ← getConstInfo ctor | throwError refuse
  let recordName := info.induct
  let product := mkApp (mkConst recordName [.zero]) ty
  let plan ← copyPermutation owner ``Aeneas.Std.core.marker.CopyI32 ty product call true refuse
  let env ← getEnv
  let some layout := getStructureInfo? env recordName | throwError refuse
  unless layout.fieldNames.size == 2 && layout.parentInfo.isEmpty do throwError refuse
  let mut fields := #[]
  for i in [:2] do
    let some proj := layout.getProjFn? i | throwError refuse
    unless (← plan.projection (mkApp2 (mkConst proj [.zero]) ty (mkBVar 0))) == i do throwError refuse
    let label := layout.fieldNames[i]!.getString!
    unless label != "__proto__" && !label.isEmpty && !label.toList.head!.isDigit &&
        label.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) do throwError refuse
    fields := fields.push (⟨label, proj, .i32⟩ : RecordField)
  let arg := fun i => input.getAppArgs[i+1]!
  let result := mkApp3 input.getAppFn ty (arg plan.left) (arg plan.right)
  let close := fun e => Expr.lam `x ty (.lam `y ty e .default) .default
  unless ← isDefEq (close plan.instantiated) (close result) do throwError refuse
  let index := fun i => if arg i == mkBVar 1 then 0 else 1
  return (⟨recordName, ctor, fields, true, false, false, #[]⟩,
    .ret (.record id [.param (index plan.left), .param (index plan.right)]), plan.equation)

-- A direct wrapper forwards exactly its three binders to a scalar
-- instantiation. Specialize the *kernel equation*, then use the usual
-- typed reifier. Never evaluate arbitrary dictionaries or unfold a
-- foreign call. The certificate rewrites both original equations.
private def specializeCopyChoice (moduleName : Name) (wrapper : Expr) : MetaM (Option (Expr × Name)) := do
  let .lam _ _ rest .default := wrapper.consumeMData | return none
  let .lam _ _ rest .default := rest.consumeMData | return none
  let .lam _ _ body .default := rest.consumeMData | return none
  let call := body.consumeMData
  let .const helper [.zero] := call.getAppFn | return none
  let [ty, instanceArg, flag, left, right] := call.getAppArgs.toList | return none
  unless [flag, left, right] == [.bvar 2, .bvar 1, .bvar 0] do return none
  let dictionary ← if ty == mkConst ``Aeneas.Std.U32 then pure ``Aeneas.Std.core.marker.CopyU32
    else if ty == mkConst ``Aeneas.Std.I32 then pure ``Aeneas.Std.core.marker.CopyI32
    else if ty == mkConst ``Bool then pure ``Aeneas.Std.core.marker.CopyBool
    else return none
  let refuse := "expected a direct scalar Copy choice"
  unless instanceArg == mkConst dictionary && validName helper.toString do throwError refuse
  let env ← getEnv
  let some owner := env.getModuleIdxFor? helper | throwError refuse
  unless env.header.moduleNames[owner.toNat]? == some moduleName do throwError refuse
  let info ← getConstInfo helper
  let some eqn ← getUnfoldEqnFor? helper (nonRec := true) | throwError refuse
  let theoremInfo ← getConstInfo eqn
  unless info.levelParams.length == 1 && theoremInfo.levelParams.length == 1 &&
      validName eqn.toString do throwError refuse
  let signature := info.type.instantiateLevelParams info.levelParams [.zero]
  let .forallE _ sort tail .implicit := signature.consumeMData | throwError refuse
  unless sort == mkSort (.succ .zero) do throwError refuse
  let .forallE _ copyTy _ .default := (tail.instantiate1 ty).consumeMData | throwError refuse
  unless copyTy == mkApp (mkConst ``Aeneas.Std.core.marker.Copy [.zero]) ty do throwError refuse
  let equation := theoremInfo.type.instantiateLevelParams theoremInfo.levelParams [.zero]
  let fn ← equationBody helper equation 0 [.zero]
  unless ← isDefEq (← inferType fn) signature do throwError refuse
  let specialized := (mkApp2 fn ty instanceArg).headBeta
  unless ← isDefEq (← inferType specialized) (← inferType wrapper) do throwError refuse
  return some (specialized, eqn)

private inductive SourceLoopShape where
  | leaf (sourceType : Expr) (irType : Scalar)
  | pair (sourceType : Expr) (left right : SourceLoopShape)
private def SourceLoopShape.sourceType : SourceLoopShape → Expr
  | .leaf ty _ | .pair ty _ _ => ty
private def SourceLoopShape.types : SourceLoopShape → List Scalar
  | .leaf _ ty => [ty]
  | .pair _ left right => left.types ++ right.types
private partial def sourceLoopShape (ty : Expr) (fuel := 64) : ExportM SourceLoopShape := do
  if fuel == 0 then throwError "functional loop state depth exceeded"
  let unfolded ← withTransparency .reducible (whnf ty)
  if head unfolded ``Prod 2 then
    return .pair ty (← sourceLoopShape unfolded.getAppArgs[0]! (fuel-1))
      (← sourceLoopShape unfolded.getAppArgs[1]! (fuel-1))
  return .leaf ty (← scalar ty)
private def SourceLoopShape.build (shape : SourceLoopShape) (offset total : Nat) : Expr × Nat :=
  match shape with
  | .leaf _ _ => (.bvar (total-offset-1), offset+1)
  | .pair _ left right =>
    let (a, offset) := left.build offset total
    let (b, offset) := right.build offset total
    (mkApp4 (mkConst ``Prod.mk [.zero,.zero]) left.sourceType right.sourceType a b, offset)
-- Reduce tuple projections without delta-reducing scalar literals/operators
-- into their implementation representations before the scalar reifier sees them.
private partial def loopProjection (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  match e with
  | .proj ``Prod index base =>
    let base := loopProjection base
    if head base ``Prod.mk 4 then loopProjection base.getAppArgs[index+2]!
    else mkProj ``Prod index base
  | _ =>
    if head e ``Prod.fst 3 then loopProjection (mkProj ``Prod 0 e.getAppArgs[2]!)
    else if head e ``Prod.snd 3 then loopProjection (mkProj ``Prod 1 e.getAppArgs[2]!)
    else e
private partial def flattenLoopValue (shape : SourceLoopShape)
    (ctx : List (Option (ScalarExpr × Scalar))) (fuel : Nat) (value : Expr) : ExportM (List ScalarExpr) := do
  match shape with
  | .leaf _ ty =>
    return [← expression ctx fuel (loopProjection value) (some ty)]
  | .pair _ left right =>
    return (← flattenLoopValue left ctx fuel (mkProj ``Prod 0 value)) ++
      (← flattenLoopValue right ctx fuel (mkProj ``Prod 1 value))

private partial def reifyLoopStep (shape : SourceLoopShape) (result : Scalar)
    (ctx : List (Option (ScalarExpr × Scalar))) (locals fuel : Nat) (e : Expr) : ExportM LoopStep := do
  if fuel == 0 then throwError "functional loop step depth exceeded"
  let e := e.consumeMData.headBeta
  let a := e.getAppArgs
  if let some body := uncurryApplication e then
    return ← reifyLoopStep shape result ctx locals (fuel-1) body
  if let .letE _ ty value body _ := e then
    let unfolded ← withTransparency .reducible (whnf ty)
    if head unfolded ``Prod 2 then
      return ← reifyLoopStep shape result ctx locals (fuel-1) (body.instantiate1 value)
    let ty ← scalar ty
    return .bind ty (.ret (← expression ctx fuel value (some ty)))
      (← reifyLoopStep shape result (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body)
  if head e ``ite 5 then
    return ← branchPredicate LoopStep.branch ctx fuel a[1]!
      (← reifyLoopStep shape result ctx locals (fuel-1) a[3]!)
      (← reifyLoopStep shape result ctx locals (fuel-1) a[4]!)
  if let some matcher ← matchMatcherApp? e then
    AeneasScalarMatcher.requireShape matcher.numParams matcher.numDiscrs matcher.remaining.size matcher.alts.size true
    let info ← getConstInfo matcher.matcherName
    let .forallE _ _ rest _ := info.type | throwError "expected loop matcher motive"
    let .forallE _ discrType rest _ := rest | throwError "expected loop matcher discriminant"
    if (← read).privateOptionalRecord && head discrType ``Option 1 then
      if let .optionalRecord id ← scalar discrType then
        let fields ← checkedOptionalShapes id
        let optionType := Scalar.optionalRecord id
        let subject ← expression ctx fuel matcher.discrs[0]! (some optionType)
        unless (← operandType ctx subject) == optionType do
          throwError "optional record loop matcher subject type mismatch"
        let (present, absent) ← reifyOptionalBranches "optional record" discrType matcher.motive matcher.alts rest
          (fun body => reifyLoopStep shape result (some (.local locals, .record id) :: ctx) (locals+1) (fuel-1) body)
          (fun body => reifyLoopStep shape result (none :: ctx) locals (fuel-1) body)
        return .matchOptionalRecord id fields subject present absent
    let ty ← matcherScalar discrType
    let subject ← expression ctx fuel matcher.discrs[0]! (some ty)
    checkMatcherSubject ctx subject ty
    let mut rest := rest
    let mut cases : List (ScalarExpr × LoopStep) := []
    let mut fallback : Option LoopStep := none
    for i in [:matcher.alts.size] do
      let .forallE _ altType next _ := rest | throwError "missing loop matcher alternative type"
      let .forallE _ binderType patternType _ := altType | throwError "unsupported loop matcher alternative"
      let .lam _ _ body .default := matcher.alts[i]! | throwError "expected explicit loop matcher alternative"
      unless patternType.getAppFn == .bvar (i+2) && patternType.getAppNumArgs == 1 do
        throwError "unsupported dependent loop pattern"
      let pattern := patternType.getAppArgs[0]!
      if i+1 == matcher.alts.size then
        unless ← isDefEq binderType discrType do throwError "expected loop scalar fallback"
        unless pattern == .bvar 0 do throwError "expected exhaustive loop fallback"
        fallback := some (← reifyLoopStep shape result (some (subject,ty) :: ctx) locals (fuel-1) body)
      else
        unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected unit-thunk loop alternative"
        cases := cases ++ [(← AeneasScalarMatcher.patternLiteral ty pattern,
          ← reifyLoopStep shape result (none :: ctx) locals (fuel-1) body)]
      rest := next
    let some otherwise := fallback | throwError "missing loop scalar fallback"
    return cases.foldr (fun (tag,arm) next => .branch (.atom (.equal subject tag)) arm next) otherwise
  if head e ``Aeneas.Std.Result.ok 2 then
    let value := a[1]!.consumeMData.headBeta
    if head value ``Aeneas.Std.ControlFlow.cont 3 then
      return .cont (← flattenLoopValue shape ctx fuel value.getAppArgs[2]!)
    if head value ``Aeneas.Std.ControlFlow.done 3 then
      return .done (← expression ctx fuel value.getAppArgs[2]! (some result))
    throwError "expected explicit loop continuation/completion"
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let alpha := if head e ``Bind.bind 6 then a[2]! else a[0]!
    let .lam _ binderType body .default := continuationLambda alpha continuation | throwError "expected explicit loop bind continuation"
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation in loop"
      return .bind .unit
        (← branchPredicate Tree.branch ctx fuel value.getAppArgs[0]! (.ret .unit) .assertFail true)
        (← reifyLoopStep shape result (some (.local locals,.unit) :: ctx) (locals+1) (fuel-1) body)
    unless ← isDefEq alpha binderType do throwError "loop bind signature mismatch"
    let ty ← scalar alpha
    return .bind ty (← reify ctx locals (fuel-1) value false true (some ty))
      (← reifyLoopStep shape result (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body)
  if head e ``Aeneas.Std.Result.fail 2 && a[1]! == mkConst ``Aeneas.Std.Error.panic then return .panic
  throwError "unsupported functional loop operation/effect: {e}"

private structure SourceLoopProof where
  shape : SourceLoopShape
  helper : Name
  equation : Name
  arguments : List ScalarExpr
  result : Scalar
  initial : List ScalarExpr
  step : LoopStep
  matchers : List Name
  textCalls : List Name

-- Pinned Aeneas emits one named local body helper per loop header. Discover it
-- from the elaborated callback and its Result/ControlFlow type, never from a
-- benchmark name or a fixed number/order of state and captured parameters.
private def reifyLoopHeader (moduleName : Name) (parameters : List Scalar)
    (result : Scalar) (e : Expr) : ExportM (Tree × SourceLoopProof) := do
  unless head e ``Aeneas.Std.loop 4 do throwError "expected Aeneas loop header"
  let args := e.getAppArgs
  let shape ← sourceLoopShape args[0]!
  let env ← getEnv
  let mut candidates : List Name := []
  for used in args[2]!.getUsedConstants do
    if let some owner := env.getModuleIdxFor? used then
      if env.header.moduleNames[owner.toNat]? == some moduleName then
        let info ← getConstInfo used
        if info.levelParams.isEmpty then
          let mut resultType := info.type
          while let .forallE _ _ body _ := resultType do resultType := body
          if head resultType ``Aeneas.Std.Result 1 &&
              head resultType.getAppArgs[0]! ``Aeneas.Std.ControlFlow 2 then
            candidates := candidates ++ [used]
  let [helper] := candidates | throwError "expected one local monomorphic loop body helper"
  let count := shape.types.length
  unless count ≤ 256 do throwError "functional loop state budget exceeded"
  let packed := (shape.build 0 count).1
  let mut applied := (mkApp (args[2]!.liftLooseBVars 0 count) packed).headBeta
  for _ in [:32] do
    if applied.getAppFn == mkConst helper then break
    if let some unfolded ← unfoldDefinition? applied (ignoreTransparency := true) then
      applied := unfolded.consumeMData.headBeta
    else
      let reduced ← withTransparency .reducible (whnf applied)
      if reduced == applied then throwError "unsupported loop callback normalization"
      applied := reduced
  unless applied.getAppFn == mkConst helper do throwError "unsupported loop callback application"
  let outer := ((parameters.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse
  let ctx := ((shape.types.zipIdx).map (fun (ty,i) => some (ScalarExpr.local i,ty))).reverse ++ outer
  let mut signature := (← getConstInfo helper).type
  let mut operands := []
  let mut normalized := #[]
  for arg in applied.getAppArgs do
    let .forallE _ ty rest .default := signature | throwError "loop body helper signature mismatch"
    let arg := loopProjection arg
    operands := operands ++ [← expression ctx 64 arg (some (← scalar ty))]
    normalized := normalized.push arg
    signature := rest.instantiate1 arg
  let expected := mkApp (mkConst ``Aeneas.Std.Result [.zero])
    (mkApp2 (mkConst ``Aeneas.Std.ControlFlow [.zero,.zero]) args[0]! args[1]!)
  unless ← isDefEq signature expected do throwError "loop body state/result signature mismatch"
  let some equation ← getUnfoldEqnFor? helper (nonRec := true) | throwError "loop body has no unfolding theorem"
  let body ← equationBody helper (← getConstInfo equation).type
  let mut matchers := []
  let mut textCalls := []
  for used in body.getUsedConstants do
    if (← getMatcherInfo? used).isSome then matchers := matchers ++ [used]
    if (← read).borrowedText && (← borrowedTextCall used).isSome then
      unless validName used.toString do throwError "invalid borrowed text source name"
      textCalls := textCalls ++ [used]
    if (← literalConst? used).isSome && validName used.toString then textCalls := textCalls ++ [used]
    if ordNames.contains used then textCalls := textCalls ++ [used]
    if ← decimalLink used then textCalls := textCalls ++ [used] ++ decimalRules
    if (← read).textMaps then textCalls := textCalls ++ (← mapRules used)
  let step ← reifyLoopStep shape result ctx count 64 (mkAppN body normalized).headBeta
  let initial ← flattenLoopValue shape outer 64 args[3]!
  return (.loop result shape.types initial step,
    ⟨shape, helper, equation, operands, result, initial, step, matchers, textCalls⟩)

-- Keep ordinary scalar export unchanged. Closed units may additionally admit
-- pinned Aeneas named loop headers, with proof metadata retained for the
-- independent source-certificate producer. This is not an unchecked export path.
private partial def declarationWithLoops (moduleName : Name) (e t : Expr)
    (params : List Scalar := []) : ExportM (List Scalar × Scalar × Tree × Option SourceLoopProof) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ signatureTy rest .default =>
      unless ← isDefEq ty signatureTy do throwError "source parameter signature mismatch"
      declarationWithLoops moduleName body rest (params ++ [← scalar signatureTy])
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      let resultType ← scalar result.getAppArgs[0]!
      if (← read).signedFields then
        unless resultType == .i32 && (params matches [.record _]) do
          throwError "expected a direct signed field on a flat record"
      if head body ``Aeneas.Std.loop 4 then
        let (tree, proof) ← reifyLoopHeader moduleName params resultType body
        return (params, resultType, tree, some proof)
      let tree ← reify ((params.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse
        0 64 body false true (some resultType)
      return (params, resultType, tree, none)

private structure RequestedHost where
  functionName : String
  externalName : String

private def loadHosts (file : String) : IO (List RequestedHost) := do
  let input ← IO.FS.readFile file
  let result : Except String (List RequestedHost) := do
    let entries ← (← Json.parse input).getArr?
    entries.toList.mapM fun entry => do
      let keys := (← entry.getObj?).toArray.map Prod.fst
      unless keys.size == 2 && keys.contains "name" && keys.contains "symbol" do
        throw "unexpected functional host descriptor"
      return ⟨← (← entry.getObjVal? "name").getStr?, ← (← entry.getObjVal? "symbol").getStr?⟩
  let .ok hosts := result | throw (IO.userError "invalid functional host declaration list")
  let functionNames := hosts.map (·.functionName)
  let externalNames := hosts.map (·.externalName)
  unless !hosts.isEmpty && hosts.length ≤ 256 &&
      functionNames.all validName && externalNames.all (fun externalName =>
        validName externalName && !externalName.contains '.') &&
      functionNames.eraseDups.length == hosts.length && externalNames.eraseDups.length == hosts.length do
    throw (IO.userError "invalid or duplicate functional host binding")
  return hosts

private partial def hostedTypes (wireRecords staticText : Bool) (signature : Expr) (parameters : List Scalar := []) :
    ExportM (List Scalar × Scalar) := do
  if let .forallE _ ty rest .default := signature then
    unless !rest.hasLooseBVars do throwError "dependent opaque host signature"
    hostedTypes wireRecords staticText rest (parameters ++ [← scalar ty])
  else
    unless head signature ``Aeneas.Std.Result 1 do throwError "functional host requires Result"
    let result ← scalar signature.getAppArgs[0]!
    match result with
    | .optionalRecord _ =>
      unless wireRecords do
        throwError "optional record host results require --host-wire-records"
    | .option .string =>
      unless (← read).optionalTextHost do
        throwError "optional text host results require --host-optional-text"
    | .str =>
      unless staticText do throwError "structural functional host results require a separate checked boundary"
    | .unit | .u32 | .bool | .string => pure ()
    | _ => throwError "structural functional host results require a separate checked boundary"
    return (parameters, result)

private structure ClosedDeclaration where
  callee : String
  parameters : List Scalar
  result : Scalar
  tree : Tree
  equation : Name
  matchers : List Name
  textCalls : List Name
  loopInfo : Option SourceLoopProof
  choiceEquation : Option Name
  negationRules : List Name

private def liveRowLayout (layout : RecordInfo) : Bool :=
  layout.complete && !layout.erased && !layout.product &&
    layout.fields.all (fun f => (f.ty == .u32 || f.ty == .bool) &&
      !f.label.isEmpty && f.label != "__proto__")

-- A successful wrapping update returns the new record. The Charon
-- witness must separately establish the live load and store.
private def wrappingStore (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let [layout] := records.toList | return false
  unless liveRowLayout layout && entry.loopInfo.isNone && entry.parameters == [.record 0] &&
      entry.result == .record 0 do return false
  let .bind .u32 (.ret (.wrap .add (.field 0 slot (.param 0)) (.literal _)))
      (.ret (.record 0 fields)) := entry.tree | return false
  let some field := layout.fields[slot]? | return false
  return field.ty == .u32 && fields.length == layout.fields.size &&
    fields.zipIdx.all (fun (v,i) =>
      if i == slot then match v with | .local 0 => true | _ => false
      else match v with | .field 0 j (.param 0) => i == j | _ => false)

-- A structural pair here represents the *successful* state transition.
-- Its effectful interpretation still requires a separate Rust place witness.
-- A functional pair tells us the field returned on normal completion.
-- A distinct check of the Rust caller must authorize the store and reload.
private def storeReload (receiver result : RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let [left, right] := result.fields.toList | return false
  unless entry.loopInfo.isNone && entry.result == .record 1 && liveRowLayout receiver &&
      result.complete && !result.erased && result.product && result.declName.toString == "_product1" &&
      right.ty == .record 0 do return false
  let same (i : Nat) : ScalarExpr → Bool
    | .field 0 j (.param 0) => i == j
    | _ => false
  match entry.parameters, entry.tree with
  | [.record 0, .bool], .ret (.record 1 [.param 1, .record 0 values]) =>
    let writes := values.zipIdx.filter fun (v,_) => match v with | .param 1 => true | _ => false
    let [(_,i)] := writes | return false
    let some field := receiver.fields[i]? | return false
    return field.ty == .bool && left.ty == .bool && values.length == receiver.fields.size &&
      values.zipIdx.all (fun (v,j) => i == j || same j v)
  | [.record 0], .bind .u32 (.add (.field 0 i (.param 0)) (.literal _))
      (.ret (.record 1 [.local 0, .record 0 values])) =>
    let some field := receiver.fields[i]? | return false
    return field.ty == .u32 && left.ty == .u32 && values.length == receiver.fields.size &&
      values.zipIdx.all (fun (v,j) =>
        if i == j then match v with | .local 0 => true | _ => false
        else same j v)
  | _, _ => return false

private def pairUpdate (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let #[receiver, result] := records | return false
  if storeReload receiver result entry then return true
  let [word] := receiver.fields.toList | return false
  let [left, right] := result.fields.toList | return false
  unless entry.loopInfo.isNone && entry.result == .record 1 &&
      receiver.complete && !receiver.erased && !receiver.product && word.ty == .u32 &&
      result.complete && !result.erased && result.product && result.declName.toString == "_product1" &&
      right.ty == .record 0 do return false
  match entry.parameters, entry.tree with
  | [.record 0, .record 0], .ret (.record 1 [.param 1, .record 0 [.literal _]]) =>
      return left.ty == .record 0
  | [.record 0], .bind .u32 (.add (.field 0 0 (.param 0)) (.literal _))
      (.bind .u32 (.add (.local 0) (.literal _))
        (.ret (.record 1 [.local 1, .record 0 [.local 1]]))) =>
      return left.ty == .u32
  | _, _ => return false

-- A move or conditional move takes the payload from exactly one parameter.
-- Either branch can represent None, including when the value is an empty String.
private def scalarOptionValue (entry : ClosedDeclaration) : Bool := Id.run do
  let .option payload := entry.result | return false
  unless (payload == .i32 || payload == .string) && entry.loopInfo.isNone do return false
  let ps := entry.parameters
  match entry.tree with
  | .ret (.some (.param 0)) => return ps == [payload]
  | .branch (.atom (.param flag)) (.ret (.some (.param value))) (.ret (.none ty))
  | .branch (.atom (.param flag)) (.ret (.none ty)) (.ret (.some (.param value))) =>
    return ps.length == 2 && ty == payload && ps[flag]? == some .bool && ps[value]? == some payload
  | _ => return false

-- A borrowed host reply can only flow directly to the approved sink.
-- The Rust metadata must separately establish the static result lifetime.
private def staticTextUnit (entries : List ClosedDeclaration) (hosted : List HostedSignature) :
    Bool := Id.run do
  let [producer] := hosted.filterMap (fun
    | (key,_,[.u32],.str) => some key
    | _ => none) | return false
  let [sink] := hosted.filterMap (fun
    | (key,_,[.str,.str],.unit) => some key
    | _ => none) | return false
  let scalarOnly := fun ty => ty == Scalar.u32 || ty == .bool || ty == .unit
  return hosted.length == 2 && entries.all (fun entry =>
    entry.loopInfo.isNone && entry.parameters.all scalarOnly && scalarOnly entry.result &&
      (match entry.tree with
       | .bind .str (.call first [.param 0]) (.call second [.strLiteral ..,.local 0]) =>
         entry.parameters == [.u32] && entry.result == .unit && first == producer && second == sink
       | tree => (callees tree).isEmpty))

-- Preserve three distinct outcomes. A skipped call is None. The original
-- opaque reply (including None) is wrapped once, without reading its payload.
private def optionalQuery (host : String) (entry : ClosedDeclaration) : Bool := Id.run do
  unless entry.parameters == [.u32] && entry.result == .option (.option .string) &&
      entry.loopInfo.isNone do return false
  let .branch (.atom (.equal (.param 0) (.literal _))) (.ret (.none (.option .string)))
      (.bind (.option .string) (.call target [.param 0]) (.ret (.some (.local 0)))) := entry.tree
    | return false
  return target == host

-- A checked String option is captured once at the JS boundary.
-- The Rust function may only inspect its discriminant.
private def textPresenceTest (entry : ClosedDeclaration) : Bool := Id.run do
  unless entry.parameters == [.option .string] && entry.result == .bool && entry.loopInfo.isNone do
    return false
  let .matchOption (.param 0) (.ret (.boolean no)) (.ret (.boolean yes)) := entry.tree
    | return false
  return no != yes

-- A hosted word computation can sequence scalar calls and construct a
-- fresh Vec without giving an import access to the vector. Track the unique
-- latest vector slot. The statement budget also bounds the number of pushes.
private def wordChoice (entry : ClosedDeclaration) : Bool := Id.run do
  unless entry.parameters == [.u32,.u32] && entry.result == .u32 && entry.loopInfo.isNone do
    return false
  let .branch (.atom (.equal (.param i) (.literal _))) (.ret (.param j)) (.ret (.literal _)) :=
    entry.tree | return false
  return i < 2 && j < 2

private def wordSequence (host : String) (helpers : List String) (slot : Nat)
    (receiver : ScalarExpr) : Tree → Bool
  | .bind .u32 (.call fnKey args) body =>
    slot < 32 && ((fnKey == host && (match args with | [.literal _] => true | _ => false)) ||
      (helpers.contains fnKey && (match args with | [.local a,.local b] => a < slot && b < slot | _ => false))) &&
      wordSequence host helpers (slot+1) receiver body
  | .bind (.vector .u32) (.vectorAppend .u32 base (.local item)) body =>
    slot < 32 && item < slot && sameReceiver receiver base &&
      wordSequence host helpers (slot+1) (.local slot) body
  | .vectorAppend .u32 base (.local item) => item < slot && sameReceiver receiver base
  | _ => false
where
  sameReceiver : ScalarExpr → ScalarExpr → Bool
    | .vectorEmpty .u32, .vectorEmpty .u32 => true
    | .local expected, .local actual => expected == actual
    | _, _ => false

private def hostedValuesUnit (entries : List ClosedDeclaration) (hosted : List HostedSignature)
    (roots : List String) : Bool := Id.run do
  let words := hosted.filterMap fun
    | (fnKey, _, [.u32], .u32) => some fnKey
    | _ => none
  let queries := hosted.filterMap fun
    | (fnKey, _, [.u32], .option .string) => some fnKey
    | _ => none
  let [host] := words | return false
  unless hosted.length == 1 + queries.length && queries.length ≤ 1 do return false
  let helpers := entries.filter (fun e => !roots.contains e.callee)
  unless helpers.all wordChoice do return false
  let builds := fun (e : ClosedDeclaration) => e.parameters.isEmpty && e.loopInfo.isNone &&
    e.result == .vector .u32 && wordSequence host (helpers.map (·.callee)) 0 (.vectorEmpty .u32) e.tree
  return entries.any builds && entries.all (fun e => !roots.contains e.callee ||
    builds e || textPresenceTest e || queries.any (fun fnKey => optionalQuery fnKey e))

-- A fresh, flat record constructed in both arms. Ordinary fields move
-- the same argument on each path. An optional field is present in
-- exactly one arm, including when its payload is false or zero.
-- All collection data originates in this unit. A vector cannot arrive
-- through a parameter or escape through multiple fields. A record option
-- remains internal even though every callee has its own source equation.
private def freshRecordUnit (records : Array RecordInfo) (entries : List ClosedDeclaration) :
    Bool := Id.run do
  let #[layout] := records | return false
  let first :: rest := entries | return false
  let word := fun ty => ty == Scalar.u32 || ty == .bool
  return layout.complete && !layout.erased && !layout.product &&
    (layout.fields.filter (fun f => f.ty == .vector .u32)).size == 1 &&
    layout.fields.all (fun f => word f.ty || f.ty == .vector .u32) &&
    first.result == .record 0 && rest.any (fun entry => entry.result == .optionalRecord 0) &&
    entries.all (fun entry => entry.parameters.all word && entry.loopInfo.isNone &&
      !(hasLoop entry.tree) && (entry.result == .record 0 || entry.result == .optionalRecord 0))

private def optionFields (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let .record id := entry.result | return false
  let some layout := records[id]? | return false
  let .branch (.atom (.param flag)) (.ret (.record l yes)) (.ret (.record r no)) := entry.tree
    | return false
  let ps := entry.parameters
  unless layout.complete && !layout.erased && !layout.product && entry.loopInfo.isNone &&
      l == id && r == id && layout.fields.size == yes.length && yes.length == no.length &&
      ps[flag]? == some .bool && ps.all (fun ty => ty == .bool || ty == .u32) do return false
  let mut found := false
  for f in layout.fields, a in yes, b in no do
    match f.ty, a, b with
    | .option payload, .some (.param i), .none ty
    | .option payload, .none ty, .some (.param i) =>
      unless ty == payload && ps[i]? == some payload do return false
      found := true
    | ty, .param i, .param j =>
      unless i == j && ps[i]? == some ty do return false
    | _, _, _ => return false
  return found

-- Only direct projection, plain argument or literal branches are exposed.
-- Conditional control flow, calls, and effects require separate authority.
private def directReturn (parameters : List Scalar) (bound : Option Scalar)
    (result : Scalar) (tree : Tree) : Bool := Id.run do
  let argument : Scalar → ScalarExpr → Bool := fun ty e =>
    match e with
    | .local 0 => bound == some ty
    | .param i => parameters[i]? == some ty
    | .literal _ => ty == .u32
    | .signedLiteral .. => ty == .i32
    | .boolean _ => ty == .bool
    | _ => false
  let .ret x := tree | return false
  match result, x with
  | .result ok err, .resultOk other v => return other == err && argument ok v
  | .result ok err, .resultErr other v => return other == ok && argument err v
  | .u32, _ | .bool, _ | .i32, _ => return argument result x
  | _, _ => return false

private def isLeaf (x : Scalar) := x == .u32 || x == .bool
private def isResultInputLeaf (x : Scalar) := isLeaf x || x == .i32

private def textResultBody (entry : ClosedDeclaration) : Bool := Id.run do
  let .branch (.atom (.param flag)) yes no := entry.tree | return false
  let ps := entry.parameters
  let success : Tree → Bool
    | .bind .string (.text .toOwned (.param view))
        (.ret (.resultOk .u32 (.local 0))) => ps[view]? == some .str
    | _ => false
  let failure : Tree → Bool
    | .ret (.resultErr .string (.literal _)) => ps.length == 2
    | .ret (.resultErr .string (.param code)) => ps.length == 3 && ps[code]? == some .u32
    | _ => false
  return entry.loopInfo.isNone && entry.result == .result .string .u32 &&
    ps[flag]? == some .bool && ((success yes && failure no) || (success no && failure yes))

-- Charon distinguishes a wildcard from an unused payload binding at the ABI.
private def optionResultBody (entry : ClosedDeclaration) : Bool := Id.run do
  let .option input :: rest := entry.parameters | return false
  let .result ok err := entry.result | return false
  let .matchOption (.param 0) no yes := entry.tree | return false
  return entry.loopInfo.isNone && (input :: ok :: err :: rest).all isLeaf &&
    directReturn entry.parameters none entry.result no &&
    directReturn entry.parameters (some input) entry.result yes

-- A 32-bit byte view may be checked by the 64-bit Lean toolchain only
-- if the selected code never computes with, receives or exports a usize.
-- Local indices come from a u32 cast or the length of the bounded view.
-- The Rust consumer independently checks the validated Core operand types.
private def sliceWord : Scalar → Bool
  | .u32 | .u8 | .bool => true
  | _ => false

private def sliceValue : Scalar → Bool
  | .record _ => true
  | ty => sliceWord ty

private def sliceAtom : ScalarExpr → Bool
  | .param _ | .local _ | .literal _ | .byteLiteral _ | .boolean _ => true
  | .field _ _ (.local _) => true
  | .cast .u32 (.local _) => true
  | _ => false

private def sliceCondition : Condition → Bool
  | .atom (.equal left right) | .less left right => sliceAtom left && sliceAtom right
  | _ => false

private def sliceReturn : ScalarExpr → Bool
  | .record _ fields => fields.all sliceAtom
  | value => sliceAtom value

private def sliceBinding (ty : Scalar) (value : Tree) : Bool :=
  match ty, value with
  | .usize, .ret (.cast .usize x) => sliceAtom x
  | .usize, .ret (.byteSliceLength (.param _)) => true
  | .u8, .byteSliceGet (.param _) (.local _) => true
  | .u32, .add a b | .u32, .sub a b => sliceAtom a && sliceAtom b
  | .record _, .call _ args => args.all sliceAtom
  | _, _ => false

private def sliceLoop : LoopStep → Bool
  | .done value => sliceReturn value
  | .cont args => args.all sliceAtom
  | .bind ty value next => sliceBinding ty value && sliceLoop next
  | .branch test yes no => sliceCondition test && sliceLoop yes && sliceLoop no
  | _ => false

private def sliceTree : Tree → Bool
  | .ret value => sliceReturn value
  | .bind ty value next => sliceBinding ty value && sliceTree next
  | .loop result states initial body =>
    sliceValue result && states.all sliceWord && initial.all sliceAtom && sliceLoop body
  | _ => false

-- Pure, fixed-width decision trees. A 32-bit source uses the same
-- byte, word and Boolean operations as the 64-bit Lean platform. Exclude
-- widths, casts, calls, storage and loops even in an unselected arm.
private def fixedAtom : ScalarExpr → Bool
  | .param _ | .local _ | .literal _ | .byteLiteral _ | .boolean _ => true
  | _ => false

private def fixedTree : Tree → Bool
  | .ret x => fixedAtom x
  | .bind ty value next => sliceWord ty && fixedTree value && fixedTree next
  | .branch (.atom (.equal a b)) yes no =>
    fixedAtom a && fixedAtom b && fixedTree yes && fixedTree no
  | _ => false

private def fixedEntry (entry : ClosedDeclaration) : Bool :=
  let port := fun ty => ty == Scalar.u32 || ty == Scalar.bool
  entry.loopInfo.isNone && entry.parameters.all port && port entry.result && fixedTree entry.tree

-- Unlike the original fixed decision profile, accept a public U8 and
-- state transitions over byte and word values. Both targets use the
-- same closed functions. No usize, cast, foreign call or heap operation may
-- enter via an intermediate or a branch that happens to be untaken.
private def bytePredicate : Condition → Bool
  | .atom (.equal a b) | .greater a b => fixedAtom a && fixedAtom b
  | _ => false

private def byteDecision : Tree → Bool
  | .ret a => fixedAtom a
  | .add a b | .sub a b => fixedAtom a && fixedAtom b
  | .bind ty value next => sliceWord ty && byteDecision value && byteDecision next
  | .branch test yes no => bytePredicate test && byteDecision yes && byteDecision no
  | _ => false

private def byteTransition : LoopStep → Bool
  | .done a => fixedAtom a
  | .cont args => args.all fixedAtom
  | .bind ty value next => sliceWord ty && byteDecision value && byteTransition next
  | .branch test yes no => bytePredicate test && byteTransition yes && byteTransition no
  | _ => false

-- Aeneas hoists a Rust loop to a private declaration. Its public
-- wrapper may call it directly with atomic arguments. Every callee
-- has its own unfolding equation and checked loop body in this unit.
private def byteControlUnit (entries : List ClosedDeclaration) (count : Nat) : Bool :=
  let roots := entries.take count
  let helpers := entries.drop count
  let loopBody := fun (entry : ClosedDeclaration) => match entry.tree with
    | .loop result states initial body =>
      entry.loopInfo.isSome && sliceWord result && states.all sliceWord &&
        initial.all fixedAtom && byteTransition body
    | _ => false
  roots.length == count &&
    entries.all (fun entry => entry.parameters.contains .u8 &&
      entry.parameters.all sliceWord && sliceWord entry.result) &&
    roots.all (fun entry => entry.loopInfo.isNone &&
      match entry.tree with
      | .call key args => args.all fixedAtom && helpers.any (fun h => h.callee == key)
      | other => byteDecision other) &&
    helpers.all (fun h => loopBody h && roots.any (fun entry =>
      match entry.tree with
      | .call key _ => h.callee == key
      | _ => false))

private def boundedByteSlice (entry : ClosedDeclaration) : Bool :=
  entry.parameters.contains .bytes && entry.parameters.all (fun ty => ty == .bytes || sliceWord ty) &&
    sliceValue entry.result && sliceTree entry.tree

private def scalarResultBody (entry : ClosedDeclaration) : Bool := Id.run do
  let valid := fun (i : Nat) => entry.parameters[i]? == some .u32
  let injected : Tree → Bool := fun
    | .ret (.resultOk .u32 (.local 0)) | .ret (.resultErr .u32 (.local 0)) => true
    | _ => false
  let arm : Tree → Bool := fun
    | .bind .u32 (.add (.param i) (.param j)) tail
    | .bind .u32 (.sub (.param i) (.param j)) tail =>
      valid i && valid j && injected tail
    | _ => false
  if let .branch (.atom (.param flag)) yes no := entry.tree then
    let .result success failure := entry.result | return false
    let direct : Tree → Bool := fun
      | .ret (.resultOk other .unit) => success == .unit && failure == other
      | tree => directReturn entry.parameters none entry.result tree
    return entry.loopInfo.isNone && entry.parameters.all isLeaf &&
      entry.parameters[flag]? == some .bool && (isLeaf success || success == .unit) &&
      isLeaf failure && direct yes && direct no
  let .branch (.less (.param a) (.param b)) yes no := entry.tree | return false
  return entry.loopInfo.isNone && entry.parameters.all (· == .u32) &&
    entry.result == .result .u32 .u32 && valid a && valid b && arm yes && arm no

-- Match a scalar Result immediately after the direct call producing
-- it. The payload is local 1 in either arm. The call result is local 0.
private def scalarRecovery (entries : List ClosedDeclaration) (entry : ClosedDeclaration) : Bool := Id.run do
  let .bind (.result .u32 .u32) (.call callee [.param 0, .param 1])
      (.matchResult (.local 0) good bad) := entry.tree | return false
  let .branch (.atom (.equal (.local 1) (.literal _))) (.ret (.literal _)) (.ret (.local 1)) := good
    | return false
  let .add (.local 1) (.literal _) := bad | return false
  return entry.loopInfo.isNone && entry.parameters == [.u32, .u32] && entry.result == .u32 &&
    entries.any (fun f => f.callee == callee && scalarResultBody f && f.parameters == entry.parameters &&
      f.result == .result .u32 .u32)

-- A one-field error constructed after checked arithmetic. Require the
-- selected body in the same closed unit as its caller, with no direct root.
private def wordConversion (entry : ClosedDeclaration) : Bool :=
  entry.parameters == [.u32] && entry.result == .record 0 && entry.loopInfo.isNone &&
    (entry.tree matches .bind .u32 (.add (.param 0) (.literal _))
      (.ret (.record 0 [.local 0])))

private def convertedWordResult (entries : List ClosedDeclaration) (entry : ClosedDeclaration) : Bool := Id.run do
  let .bind (.result .u32 .u32) (.call callee [.param 0, .param 1])
      (.matchResult (.local 0) (.ret (.resultOk (.record 0) (.local 1)))
        (.bind (.record 0) (.call converter [.local 1]) (.ret (.resultErr .u32 (.local 2))))) := entry.tree
    | return false
  return entry.loopInfo.isNone && entry.parameters == [.u32,.u32] &&
    entry.result == .result .u32 (.record 0) &&
    entries.any (fun f => f.callee == callee && scalarResultBody f && f.parameters == entry.parameters &&
      f.result == .result .u32 .u32) &&
    entries.any (fun f => f.callee == converter && wordConversion f)

-- A failed producer returns the original word residual. Only a successful
-- payload can enter the comparison and construct either inner variant.
private def nestedWordResult (entries : List ClosedDeclaration) (entry : ClosedDeclaration) : Bool := Id.run do
  let .bind (.result .u32 .u32) (.call callee [.param 0, .param 1])
      (.matchResult (.local 0) good (.ret (.resultErr (.result .u32 .bool) (.local 1)))) := entry.tree
    | return false
  let .branch (.atom (.equal (.local 1) (.literal _)))
      (.ret (.resultOk .u32 (.resultErr .u32 (.boolean _))))
      (.ret (.resultOk .u32 (.resultOk .bool (.local 1)))) := good | return false
  return entry.loopInfo.isNone && entry.parameters == [.u32, .u32] &&
    entry.result == .result (.result .u32 .bool) .u32 &&
    entries.any (fun f => f.callee == callee && scalarResultBody f && f.parameters == entry.parameters &&
      f.result == .result .u32 .u32)

-- In an immediate chain, even locals are opaque result values and odd
-- locals are successful payloads. A failed call ends the entire chain.
private def scalarTryChain (entries : List ClosedDeclaration) (entry : ClosedDeclaration) : Bool := Id.run do
  if entry.loopInfo.isSome || !entry.parameters.all (· == .u32) || entry.result != .result .u32 .u32 then
    return false
  let mut tail := entry.tree
  for i in [:9] do
    let slot := 2*i
    let word : ScalarExpr → Bool := fun
      | .param j => j < entry.parameters.length
      | .local j => j < slot && j%2 == 1
      | _ => false
    match tail with
    | .bind (.result .u32 .u32) (.call callee [a,b])
        (.matchResult (.local subject) next (.ret (.resultErr .u32 (.local residual)))) =>
      unless word a && word b && subject == slot && residual == slot+1 &&
          entries.any (fun f => f.callee == callee && scalarResultBody f && f.parameters == [.u32,.u32] &&
            f.result == .result .u32 .u32) do return false
      tail := next
    | .bind .u32 (.add a b) (.ret (.resultOk .u32 (.local n)))
    | .bind .u32 (.sub a b) (.ret (.resultOk .u32 (.local n))) =>
      return i > 0 && word a && word b && n == slot
    | _ => return false
  return false

private def flatResultRecord (r : RecordInfo) : Bool :=
  r.complete && !r.product && !r.erased && !r.fields.isEmpty && decide (r.fields.size ≤ 64) &&
    r.fields.all (fun f => isResultInputLeaf f.ty)

private def resultInputBody (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let .result ok err :: rest := entry.parameters | return false
  let .matchResult (.param 0) yes no := entry.tree | return false
  let output := match entry.result with
    | .result a b => isLeaf a && isLeaf b
    | ty => isResultInputLeaf ty
  let arm : Scalar → Tree → Bool := fun payload tree => Id.run do
    if let .record id := payload then
      let .ret (.field owner index (.local 0)) := tree | return false
      let some layout := records[id]? | return false
      let some field := layout.fields[index]? | return false
      return owner == id && field.ty == entry.result
    if payload == .unit then
      return directReturn entry.parameters none entry.result tree
    if let .add (.local 0) (.param i) := tree then
      return payload == .u32 && entry.result == .u32 && entry.parameters[i]? == some .u32
    return isResultInputLeaf payload && directReturn entry.parameters (some payload) entry.result tree
  return entry.loopInfo.isNone && output && rest.all isResultInputLeaf &&
    err != .unit && arm ok yes && arm err no

-- Only a checked selector or one or two ordered constant reads from
-- one receiver are admitted. The vector decoder below is for the pure source obligation.
-- It does not authorize copying the array at the JavaScript boundary.
-- The selected row is read before projecting its field. Keep the local
-- explicit so that an index failure cannot evaluate the projection.
private def liveRowRead (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let [layout] := records.toList | return false
  let [.vector (.record 0)] := entry.parameters | return false
  let .bind (.record 0) (.vectorIndex (.record 0) (.param 0) (.cast .usize (.literal k)))
      (.ret (.field 0 slot (.local 0))) := entry.tree | return false
  let some field := layout.fields[slot]? | return false
  return entry.loopInfo.isNone && k.val < 4294967295 && entry.result == field.ty &&
    liveRowLayout layout

-- First bind the checked outer projection. The second lookup must use
-- precisely that local, with the same leaf type and its own literal index.
private def liveNestedRead (entry : ClosedDeclaration) : Bool := Id.run do
  let [.vector rows] := entry.parameters | return false
  let .bind (.vector leaf) (.vectorIndex outer (.param 0) (.cast .usize (.literal i)))
      (.vectorIndex inner (.local 0) (.cast .usize (.literal j))) := entry.tree | return false
  return entry.loopInfo.isNone && (rows == .words || rows == .flags) && outer == rows &&
    elementScalar rows == .vector leaf && inner == leaf && entry.result == elementScalar leaf &&
    i.val < 4294967295 && j.val < 4294967295

private def liveIndexBody (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  if let [.option (.vector element)] := entry.parameters then
    let .matchOption (.param 0) (.ret fallback)
        (.vectorIndex item (.local 0) (.cast .usize (.literal k))) := entry.tree | return false
    unless item == element && entry.result == elementScalar element &&
        entry.loopInfo.isNone && k.val < 4294967295 do return false
    return match element, fallback with
      | .u32, .literal _ | .bool, .boolean _ => true
      | _, _ => false
  if let [.record id] := entry.parameters then
    let some layout := records[id]? | return false
    let [field] := layout.fields.toList | return false
    let .vector element := field.ty | return false
    let .vectorIndex item (.field parent 0 (.param 0)) (.cast .usize (.literal k)) := entry.tree
      | return false
    return layout.complete && !layout.erased && !layout.product && id == parent &&
      field.label != "__proto__" && !field.label.isEmpty && k.val < 4294967295 &&
      (element == .u32 || element == .bool) && item == element &&
      entry.result == elementScalar element && entry.loopInfo.isNone
  if let [.vector element] := entry.parameters then
    unless (element == .u32 || element == .bool || element == .i32) && entry.result == elementScalar element &&
        entry.loopInfo.isNone do return false
    let lookup : Tree → Bool := fun
      | .vectorIndex item (.param 0) (.cast .usize (.literal k)) => item == element && k.val < 4294967295
      | _ => false
    match entry.tree with
    | .bind .u32 first (.bind .u32 second (.add (.local 0) (.local 1)))
    | .bind .u32 first (.bind .u32 second (.sub (.local 0) (.local 1))) =>
        return element == .u32 && lookup first && lookup second
    | tree => return lookup tree

  let [.vector element, .u32] := entry.parameters | return false
  unless (element == .u32 || element == .bool || element == .i32) && entry.result == elementScalar element &&
      entry.loopInfo.isNone do return false
  let suffix := fun (input : ScalarExpr) (slot : Nat) (tail : Tree) =>
    match tail with
    | .bind .usize (.ret (.cast .usize value)) (.vectorIndex item (.param 0) (.local index)) =>
      item == element && index == slot && match input, value with
        | .param 1, .param 1 | .local 0, .local 0 => true
        | _, _ => false
    | _ => false
  match entry.tree with
  | .bind .u32 (.add (.param 1) (.literal _)) tail
  | .bind .u32 (.sub (.param 1) (.literal _)) tail => return suffix (.local 0) 1 tail
  | tree => return suffix (.param 1) 0 tree

private def scalarOffset (entry : ClosedDeclaration) : Bool :=
  entry.loopInfo.isNone && entry.parameters == [.u32] && entry.result == .u32 &&
    match entry.tree with
    | .add (.param 0) (.literal _) | .sub (.param 0) (.literal _) => true
    | _ => false

-- Pure state results do not distinguish an owned move from a mutable
-- parameter. These shapes still need an independent Rust ABI witness.
private def liveUpdateSteps (element : VectorElement) (slot : Nat) :
    Tree → Option (List Nat)
  | .bind (.vector ty) (.vectorAppend item base (.param arg)) tail => do
    guard (ty == element && item == element)
    match slot, base with
    | 0, .param 0 => pure ()
    | n+1, .local i => guard (i == n)
    | _, _ => none
    return arg :: (← liveUpdateSteps element (slot+1) tail)
  | .vectorAppend item base (.param arg) => do
    guard (item == element)
    match slot, base with
    | 0, .param 0 => pure ()
    | n+1, .local i => guard (i == n)
    | _, _ => none
    return [arg]
  | _ => none

-- One ordered front removal, optionally following the source's single push.
-- Never infer public mutability or the splice protocol from a pure result.
private def frontRemovePushes (records : Array RecordInfo) (entry : ClosedDeclaration) : Option Nat := do
  guard entry.loopInfo.isNone
  let .vector item :: args := entry.parameters | none
  if let .bind (.record 0) (.vectorRemoveFront .u32 0 (.param 0))
      (.ret (.field 0 0 (.local 0))) := entry.tree then
    let [product] := records.toList | none
    guard (entry.result == .u32 && item == .u32 && args.isEmpty && product.product &&
      product.fields.toList.map (·.ty) == [.u32, .vector .u32])
    return 0
  let .record id := entry.result | none
  let some product := records[id]? | none
  guard (product.product && product.fields.toList.map (·.ty) == [elementScalar item, .vector item])
  match item, args, entry.tree with
  | .u32, [.u32], .bind (.vector .u32) (.vectorAppend .u32 (.param 0) (.param 1))
      (.vectorRemoveFront .u32 ret (.local 0)) =>
    guard (id == 0 && records.size == 1 && ret == id)
    return 1
  | .u32, [], .vectorRemoveFront .u32 ret (.param 0) =>
    guard (id == 0 && records.size == 1 && ret == id)
    return 0
  | .record row, [], .vectorRemoveFront (.record actual) ret (.param 0) =>
    let some record := records[row]? | none
    guard (id == 1 && row == 0 && records.size == 2 && ret == id && row == actual && !record.product && !record.erased && record.complete &&
      !record.fields.isEmpty && record.fields.all (fun f => f.ty == .u32 || f.ty == .bool))
    return 0
  | _, _, _ => none

-- Direct field selection keeps the presence test and payload observation
-- separate. An optional result must construct a fresh record from inputs.
private def liveRecordOption (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let [layout] := records.toList | return false
  unless entry.loopInfo.isNone && liveRowLayout layout && !layout.fields.isEmpty do return false
  match entry.parameters, entry.result, entry.tree with
  | [.optionalRecord 0], result, .matchOptionalRecord 0 _ (.param 0)
      (.ret (.field 0 index (.local 0))) (.ret fallback) =>
    let some field := layout.fields[index]? | return false
    unless field.ty == result do return false
    return match result, fallback with
      | .u32, .literal _ | .bool, .boolean _ => true
      | _, _ => false
  | inputs, .optionalRecord 0, .branch (.atom (.param k))
      (.ret (.optionalRecordSome 0 _ (.record 0 values))) (.ret (.optionalRecordNone 0)) =>
    return inputs[k]? == some .bool && inputs == layout.fields.toList.map (·.ty) &&
      inputs.length == values.length && values.zipIdx.all (fun (v,i) =>
        match v with | .param j => i == j | _ => false)
  | _, _, _ => return false

-- The public optional-record layout can also support a checked sum. Both
-- reads must refer to that row, one per formal in source evaluation order.
private def fieldSumCompanion (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let [layout] := records.toList | return false
  let .add (.field 0 i (.param 0)) (.field 0 j (.param 1)) := entry.tree | return false
  let word := fun k : Nat => (layout.fields[k]?).any (·.ty == .u32)
  return entry.loopInfo.isNone && liveRowLayout layout && entry.parameters == [.record 0, .record 0] &&
    entry.result == .u32 && word i && word j

-- A new nominal row has one evaluated scalar argument. The remaining
-- fields are pure literals. The Rust witness supplies the mutable loan.
private def liveRowAppend (records : Array RecordInfo) (entry : ClosedDeclaration) : Option Nat := do
  let [layout] := records.toList | none
  let [.vector (.record 0), argument] := entry.parameters | none
  let .vectorAppend (.record 0) (.param 0) (.record 0 values) := entry.tree | none
  guard (entry.loopInfo.isNone && entry.result == .vector (.record 0) &&
    liveRowLayout layout && values.length == layout.fields.size)
  guard ((values.filter (fun v => v matches .param 1)).length == 1)
  guard ((layout.fields.toList.zip values).all fun (field, value) =>
    match value with
    | .param 1 => argument == field.ty
    | .literal _ => field.ty == .u32
    | .boolean _ => field.ty == .bool
    | _ => false)
  return 1

private def liveUpdateCount (records : Array RecordInfo) (entry : ClosedDeclaration) : Option Nat := do
  if !records.isEmpty then return ← liveRowAppend records entry
  let .vector element :: args := entry.parameters | none
  guard ((element == .u32 || element == .bool || element == .i32) && entry.result == .vector element &&
    entry.loopInfo.isNone && args.all (· == elementScalar element))
  if args.isEmpty then
    let .ret (.param 0) := entry.tree | none
    return 0
  let order ← liveUpdateSteps element 0 entry.tree
  guard (element != .i32 || order.length == 1)
  guard (order.all (fun i => i > 0 && i ≤ args.length) &&
    (List.range args.length).all (fun i => order.contains (i+1)))
  return order.length

-- Mixed borrowed writes retain one source document and the public order.
-- Only vector appends require capacity. A reconstructed product identifies
-- the copied field but cannot by itself authorize a live JavaScript setter.
private def directWordPush (entry : ClosedDeclaration) : Bool := Id.run do
  let [.vector ty, arg] := entry.parameters | return false
  let .vectorAppend item (.param 0) (.param 1) := entry.tree | return false
  return entry.loopInfo.isNone && (ty == .bool || ty == .u32) && ty == item &&
    arg == elementScalar ty && entry.result == .vector ty

private def directFieldCopy (records : Array RecordInfo) (entry : ClosedDeclaration) : Bool := Id.run do
  let [layout] := records.toList | return false
  unless liveRowLayout layout && entry.loopInfo.isNone &&
      entry.parameters == [.record 0, .record 0] && entry.result == .record 0 do return false
  let .ret (.record 0 values) := entry.tree | return false
  unless values.length == layout.fields.size do return false
  let mut copied := false
  for (value, i) in values.zipIdx do
    match value with
    | .field 0 j (.param 0) => unless i == j do return false
    | .field 0 j (.param 1) =>
      let some src := layout.fields[j]? | return false
      let some dst := layout.fields[i]? | return false
      unless !copied && src.ty == .u32 && dst.ty == .u32 do return false
      copied := true
    | _ => return false
  return copied

-- Match the original source only on the dense vector domain. The JSON
-- equality and the callee decoding claims remain unconditional.
private def liveUpdateProof (count : Nat) : String × String × List String :=
  if count == 0 then ("","",[]) else
  let slots := List.range count
  let room := slots.map fun n => s!"room{n}"
  let facts := slots.map fun n =>
    let offset := if n == 0 then "" else s!" + {n}"
    s!"  have room{n} : p0.val.length{offset} < 4294967295 := by omega\n"
  (s!" (capacity : p0.val.length + {count} ≤ 4294967295)", String.join facts, room)

private structure DecodeCheck where
  binder : String
  input : String
  decoder : String

private def DecodeCheck.source (check : DecodeCheck) : String :=
  check.decoder ++ " " ++ check.input

private def DecodeCheck.binding (check : DecodeCheck) : String :=
  s!"let some {check.binder} := {check.source} | .fail .undef"

-- Reuse exact aggregate decoding for actual calls and functional loop results.
private structure ParameterPlan where
  pattern : String
  source : String
  patternIsBinding : Bool := false
  checks : List DecodeCheck := []
  recordCodecs : List Nat := []
  vectorCodecs : List VectorElement := []
  optionalVectors : List VectorElement := []
  optionalScalars : List String := []
  enumCodecs : List Nat := []
  optionalRecordCodecs : List Nat := []

private def vectorDecoderName : VectorElement → String
  | .words => "decodePrivateVectorWords"
  | .flags => "decodePrivateVectorFlags"
  | .i32 => "decodePrivateVectorI32"
  | .f64 => "decodePrivateVectorF64"
  | .u32 => "decodePrivateVectorU32"
  | .u8 => "decodePrivateVectorU8"
  | .bool => "decodePrivateVectorBool"
  | .string => "decodePrivateVectorString"
  | .record id => s!"decodePrivateVectorRecord{id}"

private def enumDecoderName (id : Nat) : String := s!"decodePrivateEnum{id}"

private def enumLiteralDecoderName (id index : Nat) : String :=
  s!"{enumDecoderName id}_literal{index}"

private def optionalRecordDecoderName (id : Nat) : String := s!"decodePrivateOptionalRecord{id}"

private partial def parameterPlan (records : Array RecordInfo) (ty : Scalar) (stem : String)
    (privateVectors privateEnums : Bool) (fuel := 256) (optionalRecords := false)
    (liveIndex := false) (optionResults := false) (resultInputs := false) (textPresence := false)
    (checkedWords := false) (optionInputs := false) : IO ParameterPlan := do
  if fuel == 0 then throw (IO.userError "record codec depth exceeded")
  match ty with
  | .enumResult _ => throw (IO.userError "functional enum result parameters require a separate decoder")
  | .option (.vector element) =>
    unless liveIndex && (element == .u32 || element == .bool) do
      throw (IO.userError "Aeneas option parameters are outside current admission")
    let raw := stem ++ "raw"
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalVectors := [element]
      checks := [⟨stem, raw, vectorDecoderName element ++ "Option"⟩] }
  | .option payload =>
    let refused := IO.userError "Aeneas option parameters are outside current admission"
    let item ← match payload with
      | .u32 => if optionResults || checkedWords then pure "decodeWord" else throw refused
      | .i32 => if checkedWords then pure "decodeSigned" else throw refused
      | .bool => if optionResults || optionInputs then pure "decodeFlag" else throw refused
      | .string => if textPresence then pure "decodeOwnedText" else throw refused
      | _ => throw refused
    let raw := stem ++ "raw"
    let decoder := "AeneasPrivateDecoders." ++ item
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalScalars := [if payload == .i32 then "AeneasPrivateDecoders.decodeOptionalSigned_roundtrip"
                           else decoder ++ "_roundtrip"]
      checks := [⟨stem, raw, "AeneasPrivateDecoders.decodeMaybe " ++ decoder⟩] }
  | .result a b =>
    unless resultInputs do throw (IO.userError "Rust Result inputs require a separate decoder")
    let decoder : Scalar → IO String
      | .unit => pure "AeneasPrivateDecoders.decodeUnit"
      | .u32 => pure "AeneasPrivateDecoders.decodeWord"
      | .bool => pure "AeneasPrivateDecoders.decodeFlag"
      | .i32 => pure "AeneasPrivateDecoders.decodeSigned"
      | .record id => pure s!"decodeResultPayload{id}"
      | _ => throw (IO.userError "unsupported Rust Result payload")
    let pair := (← decoder a) ++ " " ++ (← decoder b)
    let rule : Scalar → String
      | .record id => s!"decodeResultPayload{id}_roundtrip"
      | _ => "(fun _ => rfl)"
    let codec := "AeneasPrivateDecoders.decodeDataResult"
    let raw := stem ++ "raw"
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalScalars := [codec ++ "_roundtrip " ++ valueCtor a ++ " " ++ valueCtor b ++ " " ++ pair ++
        " " ++ rule a ++ " " ++ rule b]
      checks := [⟨stem, raw, codec ++ " " ++ pair⟩] }
  | .optionalRecord id =>
    unless optionalRecords && records[id]!.fields.all (fun field =>
      [.u32, .u8, .bool, .string].contains field.ty) do
      throw (IO.userError "functional optional record parameters require a separate decoder")
    let raw := stem ++ "raw"
    return {
      pattern := raw
      source := stem
      patternIsBinding := true
      optionalRecordCodecs := [id]
      checks := [⟨stem, raw, optionalRecordDecoderName id⟩] }
  | .vector element =>
      unless privateVectors do
        throw (IO.userError "functional vector parameters require a separate decoder")
      let raw := stem ++ "raw"
      return {
        pattern := raw
        source := stem
        patternIsBinding := true
        vectorCodecs := [element]
        checks := [⟨stem, raw, vectorDecoderName element⟩] }
  | .enumeration id =>
      unless privateEnums do
        throw (IO.userError "functional enum parameters require a separate decoder")
      let raw := stem ++ "raw"
      return {
        pattern := raw
        source := stem
        patternIsBinding := true
        enumCodecs := [id]
        checks := [⟨stem, raw, enumDecoderName id⟩] }
  | .record id =>
      let record := records[id]!
      unless record.variants.isEmpty do
        let raw := stem ++ "raw"
        return {
          pattern := raw
          source := stem
          patternIsBinding := true
          checks := [⟨stem, raw, s!"decodePayload{id}"⟩] }
      let fields ← record.fields.toList.zipIdx |>.mapM (fun (field,index) =>
        parameterPlan records field.ty s!"{stem}f{index}" privateVectors privateEnums (fuel-1) optionalRecords)
      return {
        pattern := s!"(Value.record {id} [" ++ String.intercalate "," (fields.map (·.pattern)) ++ "])"
        source := "(_root_." ++ record.ctor.toString ++ " " ++ String.intercalate " " (fields.map (·.source)) ++ ")"
        checks := fields.flatMap (·.checks)
        recordCodecs := id :: fields.flatMap (·.recordCodecs)
        vectorCodecs := fields.flatMap (·.vectorCodecs)
        enumCodecs := fields.flatMap (·.enumCodecs)
        optionalRecordCodecs := fields.flatMap (·.optionalRecordCodecs) }
  | _ => return {pattern := s!"({valueCtor ty} {stem})", source := stem}

private def aggregateRoundtripRules (plans : List ParameterPlan) : List String :=
  (plans.flatMap (·.recordCodecs)).eraseDups.map (fun id => s!"encodeRecord{id}") ++
    (plans.flatMap (·.checks)).filterMap (fun check =>
      if check.decoder.startsWith "decodePayload" then some (check.decoder ++ "_roundtrip") else none) ++
    (plans.flatMap (·.vectorCodecs)).eraseDups.map (fun element => vectorDecoderName element ++ "_roundtrip") ++
    (plans.flatMap (·.optionalScalars)).eraseDups ++
    (plans.flatMap (·.optionalVectors)).eraseDups.map (fun element => vectorDecoderName element ++ "Option_roundtrip") ++
    (plans.flatMap (·.enumCodecs)).eraseDups.map (fun id => enumDecoderName id ++ "_roundtrip") ++
    (plans.flatMap (·.optionalRecordCodecs)).eraseDups.map (fun id => optionalRecordDecoderName id ++ "_roundtrip")

private def decodePattern (records : Array RecordInfo) (ty : Scalar) (stem : String) :
    IO (String × String) := do
  let plan ← parameterPlan records ty stem false false
  return (plan.pattern, plan.source)

-- Positional fields describe the private representation. Public names and
-- the read order of each selected variant are supplied by the Rust witness.
private def payloadCodec (records : Array RecordInfo) (base := 0) : String := Id.run do
  let mut code := "def encodeRecord" ++ toString base ++ " (value : _root_." ++ records[base]!.declName.toString ++
    ") : Value := match value with\n"
  let width := records[base]!.fields.size
  for i in [base+1:base+1+width] do
    let arm := records[i]!
    let args := (List.range arm.fields.size).map fun j => s!"a{j}"
    let fields := (arm.fields.toList.zip args).map fun (field,x) => valueCtor field.ty ++ " " ++ x
    let payload := "Value.optSome (Value.record " ++ toString i ++ " [" ++ String.intercalate "," fields ++ "])"
    let slots := (List.range width).map fun j => if base+j+1 == i then payload else "Value.optNone"
    code := code ++ "  | _root_." ++ arm.ctor.toString ++ " " ++ String.intercalate " " args ++
      " => Value.record " ++ toString base ++ " [" ++ String.intercalate "," slots ++ "]\n"
  return code

-- Decode only a single active row and check each child using its
-- own nominal codec before applying the corresponding constructor.
private def nestedDecoder (records : Array RecordInfo) (base : Nat) : String := Id.run do
  let mut code := s!"def decodePayload{base} : Value → Option _root_." ++ records[base]!.declName.toString ++ "\n"
  let width := records[base]!.fields.size
  for i in [base+1:base+1+width] do
    let row := records[i]!
    let args := (List.range row.fields.size).map fun j => s!"p{j}"
    let mut fields := #[]
    let mut checks := ""
    for (field, x) in row.fields.toList.zip args do
      match field.ty with
      | .record id =>
        fields := fields.push ("raw" ++ x)
        checks := checks ++ s!"      let {x} ← decodePayload{id} raw{x}\n"
      | ty => fields := fields.push (valueCtor ty ++ " " ++ x)
    let child := "Value.optSome (Value.record " ++ toString i ++ " [" ++ String.intercalate "," fields.toList ++ "])"
    let slots := (List.range width).map fun j => if base+j+1 == i then child else "Value.optNone"
    code := code ++ s!"  | Value.record {base} [" ++ String.intercalate "," slots ++ "] => do\n" ++
      checks ++ "      pure (_root_." ++ row.ctor.toString ++ " " ++ String.intercalate " " args ++ ")\n"
  return code ++ "  | _ => none\n"

private def nestedCases (records : Array RecordInfo) (id : Nat) : String := Id.run do
  let mut tactic := "cases p0\n"
  for slot in [:records[id]!.fields.size] do
    let row := records[id+1+slot]!
    if let some index := row.fields.findIdx? (fun f => f.ty matches .record _) then
      let args := (List.range row.fields.size).map fun j => s!"field{j}"
      tactic := tactic ++ "  case' " ++ row.ctor.getString! ++ " " ++ String.intercalate " " args ++
        s!" => cases field{index}\n"
  return tactic ++ "  all_goals "

private def payloadDecoder (records : Array RecordInfo) : String := Id.run do
  let mut code := "def decodePayload : Value → Option _root_." ++ records[0]!.declName.toString ++ "\n"
  for i in [1:records.size] do
    let row := records[i]!
    let args := (List.range row.fields.size).map fun j => s!"p{j}"
    let fields := (row.fields.toList.zip args).map fun (f,x) => valueCtor f.ty ++ " " ++ x
    let child := "Value.optSome (Value.record " ++ toString i ++ " [" ++ String.intercalate "," fields ++ "])"
    let slots := (List.range (records.size-1)).map fun j => if j+1 == i then child else "Value.optNone"
    code := code ++ "  | Value.record 0 [" ++ String.intercalate "," slots ++ "] => some (_root_." ++
      row.ctor.toString ++ " " ++ String.intercalate " " args ++ ")\n"
  return code ++ "  | _ => none\n"

-- A fresh variant may reuse a bound word more than once, or contain
-- exactly the result of one checked addition. No raw payload escapes.
private def mappedPayload (records : Array RecordInfo) (field : ScalarExpr → Bool) (arm : Tree) :
    Bool := Id.run do
  let (slots, summed) ← match arm with
    | .ret (.record 0 slots) => pure (slots, false)
    | .bind .u32 (.add x y) (.ret (.record 0 slots)) =>
      unless field x && field y do return false
      pure (slots, true)
    | _ => return false
  unless slots.length + 1 == records.size do return false
  let mut seen := false
  for (slot,i) in slots.zipIdx do
    match slot with
    | .none (.record j) => unless j == i+1 do return false
    | .some (.record j args) =>
      unless !seen && j == i+1 && args.length == records[j]!.fields.size &&
          records[j]!.fields.all (·.ty == .u32) do return false
      if summed then
        let [.local 1] := args | return false
      else unless args.all field do return false
      seen := true
    | _ => return false
  return seen

-- Exactly one binary root. The first match may test a bound word before
-- demanding the second tag. Only selected rows contribute operands.
private def payloadPair (records : Array RecordInfo) (entries : List ClosedDeclaration) : Bool := Id.run do
  let [e] := entries | return false
  unless e.parameters == [.record 0, .record 0] && e.result == .u32 && e.loopInfo.isNone &&
      (records.toList.drop 1).all (fun r => r.fields.all (·.ty == .u32)) do return false
  let rec valid : Nat → List Nat → Tree → Bool
    | 0, _, _ => false
    | fuel+1, rows, tree => Id.run do
      let field : ScalarExpr → Bool := fun x => match x with
        | .field id j (.local k) => rows[k]? == some id && (records[id]?.bind (·.fields[j]?)).isSome
        | _ => false
      match tree with
      | .matchOption .. =>
        if rows.length ≥ 2 then return false
        let mut node := tree
        for i in [1:records.size] do
          let .matchOption (.field 0 slot (.param index)) rest arm := node | return false
          unless index == rows.length && slot+1 == i && valid fuel (rows ++ [i]) arm do return false
          node := rest
        return match node with | .panic => true | _ => false
      | .branch (.atom (.equal x (.literal _))) yes no =>
        return field x && valid fuel rows yes && valid fuel rows no
      | .ret (.literal _) => return true
      | .ret x => return field x
      | .add x y => return field x && field y
      | _ => return false
  return match e.tree with
    | .matchOption .. => valid 4 [] e.tree
    | _ => false

private def payloadRead (records : Array RecordInfo) (entries : List ClosedDeclaration)
    (mapping : Bool) : Bool := Id.run do
  let result := if mapping then Scalar.record 0 else Scalar.u32
  unless (!mapping || entries.length == 1) &&
      entries.all (fun e => e.parameters == [.record 0] && e.result == result && e.loopInfo.isNone) do
    return false
  let mut tree ← match entries with
    | [entry] => pure entry.tree
    | [caller,helper] =>
      let .call target [.param 0] := caller.tree | return false
      unless target == helper.callee do return false
      pure helper.tree
    | _ => return false
  for i in [1:records.size] do
    let .matchOption (.field 0 slot (.param 0)) rest arm := tree | return false
    unless slot + 1 == i do return false
    let field : ScalarExpr → Bool := fun e => match e with
      | .field id j (.local 0) => id == i && (records[i]!.fields[j]?).any (·.ty == .u32)
      | _ => false
    if mapping then
      unless mappedPayload records field arm do return false
    else
      match arm with
      | .ret (.literal _) => pure ()
      | .ret x => unless field x do return false
      | .add x y => unless field x && field y do return false
      | _ => return false
    tree := rest
  return match tree with | .panic => true | _ => false

-- A root constructs one outer variant. A branch may first bind the
-- result of one scalar child constructor and put it in that variant.
private def nestedConstructors (records : Array RecordInfo) (bases : List Nat)
    (entries : List ClosedDeclaration) : Bool := Id.run do
  let input := fun arg => match arg with
    | ScalarExpr.param _ | .literal _ | .boolean _ => true
    | _ => false
  let rec valid (base : Nat) : Nat → Tree → Bool
    | 0, _ => false
    | n+1, .branch (.atom (.param _)) yes no
    | n+1, .branch (.atom (.equal (.param _) (.literal _))) yes no => valid base n yes && valid base n no
    | _+1, tree => Id.run do
      let some (bound, result) := (match tree with
        | .bind (.record id) (.call callee args) (.ret value) =>
          if base == 0 && id != 0 && bases.contains id && args.all input &&
              (entries.drop 1).any (fun (helper : ClosedDeclaration) => helper.callee == callee && helper.result == Scalar.record id)
          then some (some id, value) else none
        | .ret value => some (none, value)
        | _ => none) | return false
      let .record id slots := result | return false
      unless id == base && slots.length == records[base]!.fields.size do return false
      let mut active := false
      let mut used := false
      for (slot, i) in slots.zipIdx do
        let row := base + i + 1
        match slot with
        | .none (.record k) => unless k == row do return false
        | .some (.record k args) =>
          unless k == row && !active && args.length == records[row]!.fields.size do return false
          active := true
          for (arg, field) in args.zip records[row]!.fields.toList do
            match arg, field.ty with
            | .local 0, .record tag =>
              unless !used && bound == some tag do return false
              used := true
            | _, .u32 | _, .bool => unless input arg do return false
            | _, _ => return false
        | _ => return false
      return active && used == bound.isSome
  unless bases.length ≥ 2 && entries.length ≥ 2 &&
      bases.foldl (fun n id => n + 1 + records[id]!.fields.size) 0 == records.size do return false
  for (entry, i) in entries.zipIdx do
    let .record base := entry.result | return false
    unless (base == 0) == (i == 0) && bases.contains base && entry.loopInfo.isNone &&
        entry.parameters.all (fun p => p == .u32 || p == .bool) && valid base 33 entry.tree do return false
  return true

private def payloadOutput (width : Nat) (entry : ClosedDeclaration) : Bool := Id.run do
  let rec valid : Nat → Tree → Bool
    | 0, _ => false
    | _+1, .ret (.record 0 slots) =>
      slots.length == width && (slots.filter (fun slot => match slot with
        | .some _ => true
        | _ => false)).length == 1 &&
      slots.zipIdx.all fun (slot, i) => match slot with
        | .none (.record j) => j == i + 1
        | .some (.record j args) => j == i + 1 && args.all fun arg => match arg with
          | .param _ | .literal _ | .boolean _ => true
          | _ => false
        | _ => false
    | n+1, .branch (.atom (.param _)) yes no
    | n+1, .branch (.atom (.equal (.param _) (.literal _))) yes no => valid n yes && valid n no
    | _, _ => false
  return entry.parameters.all (fun p => p == .u32 || p == .bool) &&
    entry.result == .record 0 && entry.loopInfo.isNone && valid 33 entry.tree

-- A scalar call builds one fresh variant. The enclosing record takes
-- that value once and fills its other fields directly from parameters.
private def payloadRecord (records : Array RecordInfo) (entries : List ClosedDeclaration) : Bool := Id.run do
  let [root, helper] := entries | return false
  let some outer := records[0]? | return false
  let id := outer.fields.size + 1
  let some layout := records[id]? | return false
  unless records.size == id + 1 && layout.complete && !layout.product && !layout.erased &&
      root.result == .record id && root.loopInfo.isNone && payloadOutput outer.fields.size helper &&
      root.parameters.all (fun t => t == .bool || t == .u32) do return false
  let .bind (.record 0) (.call callee args) (.ret (.record result values)) := root.tree | return false
  unless result == id && callee == helper.callee && args.length == helper.parameters.length &&
      args.all (fun v => v matches .param _) && values.length == layout.fields.size do return false
  let mut nested := false
  for (field, value) in layout.fields.toList.zip values do
    match field.ty, value with
    | .record 0, .local 0 =>
      if nested then return false
      nested := true
    | .u32, .param _ | .bool, .param _ => pure ()
    | _, _ => return false
  return nested

-- The matched record must be freshly returned by the checked builder.
-- No getters, borrowed records or intermediate values enter the public ABI.
private def payloadObservation (records : Array RecordInfo) (entries : List ClosedDeclaration) : Bool := Id.run do
  let [caller,make,observe,construct] := entries | return false
  unless payloadRecord records [make,construct] && caller.loopInfo.isNone &&
      caller.result == .u32 && caller.parameters.all (fun t => t == .u32 || t == .bool) &&
      payloadRead (records.extract 0 (records.size-1)) [observe] false do return false
  let .bind (.record id) (.call callee args) body := caller.tree | return false
  unless id + 1 == records.size && callee == make.callee && args.length == make.parameters.length &&
      args.all (fun e => e matches .param _) do return false
  let mut tree := body
  for j in [:records[0]!.fields.size] do
    let .matchOption (.field 0 n (.field recId field (.local 0))) rest arm := tree | return false
    unless n == j && recId == id && (records[id]!.fields[field]?).any (·.ty == .record 0) do return false
    match arm with
    | .call target [.field k f (.local 0)] =>
      unless target == observe.callee && k == id && f == field do return false
    | .ret (.field k f (.local 0)) =>
      unless k == id && (records[id]!.fields[f]?).any (·.ty == .u32) do return false
    | _ => return false
    tree := rest
  return tree matches .panic

private def payloadSlotDefaultText : Scalar → String
  | .u8 => "Value.byte (U8.ofNatCore 0 (by decide))"
  | .bool => "Value.boolean false"
  | _ => "Value.uint (U32.ofNatCore 0 (by decide))"
-- Encoder by constructor, decoder by tag, and the roundtrip the call
-- decoders use. The decoder does not check unused slots; it is only ever
-- applied to values the encoder produced (no payload enum reaches the
-- export boundary or a loop state).
private def scalarPayloadCodec (records : Array RecordInfo) (id : Nat) : String :=
  let record := records[id]!
  let ty := "_root_." ++ record.declName.toString
  let slots := (List.range record.fields.size).drop 1
  let encodeArms := record.variants.toList.zipIdx.map fun ((ctor, own), tag) =>
    let binders := (List.range own.size).map (fun k => s!"f{k}")
    let values := slots.map fun slot =>
      match own.idxOf? slot with
      | some k => valueCtor record.fields[slot]!.ty ++ s!" f{k}"
      | none => payloadSlotDefaultText record.fields[slot]!.ty
    s!"  | _root_.{ctor} " ++ String.intercalate " " binders ++ s!" => Value.record {id} [Value.uint (U32.ofNatCore {tag} (by decide))," ++
      String.intercalate "," values ++ "]\n"
  let decodeArms := record.variants.toList.zipIdx.map fun ((ctor, own), tag) =>
    let build := s!"some (_root_.{ctor} " ++ String.intercalate " " ((List.range own.size).map (fun k => s!"a{k}")) ++ ")"
    let body := if own.isEmpty then build else
      "match " ++ String.intercalate ", " (own.toList.map (fun slot => s!"x{slot}")) ++ " with\n      | " ++
        String.intercalate ", " (own.toList.zipIdx.map (fun (slot, k) => s!"{valueCtor records[id]!.fields[slot]!.ty} a{k}")) ++
        s!" => {build}\n      | " ++ String.intercalate ", " (own.toList.map (fun _ => "_")) ++ " => none"
    s!"    if t.bv = (U32.ofNatCore {tag} (by decide)).bv then\n      {body}\n    else\n"
  s!"def encodeRecord{id} (value : {ty}) : Value := match value with\n" ++ String.join encodeArms ++
  s!"def decodePayloadLax{id} : Value → Option {ty}\n  | Value.record {id} [Value.uint t," ++
    String.intercalate "," (slots.map (fun slot => s!"x{slot}")) ++ "] =>\n" ++ String.join decodeArms ++ "    none\n  | _ => none\n" ++
  -- Exact: only a value the encoder produces decodes.
  s!"def decodePayload{id} (value : Value) : Option {ty} := match decodePayloadLax{id} value with\n" ++
  s!"  | some item => if AeneasScalar.sameValue (encodeRecord{id} item) value then some item else none\n  | none => none\n" ++
  s!"theorem decodePayload{id}_roundtrip (value : {ty}) : decodePayload{id} (encodeRecord{id} value) = some value := by\n" ++
  s!"  cases value <;> simp [decodePayload{id}, decodePayloadLax{id}, encodeRecord{id}, AeneasScalar.sameValue, AeneasScalar.sameValues, AeneasScalar.u32_literal_bv_eq]\n" ++
  s!"theorem decodePayload{id}_sound (value : Value) (item : {ty}) (h : decodePayload{id} value = some item) : encodeRecord{id} item = value := by\n" ++
  s!"  simp only [decodePayload{id}] at h\n  cases hl : decodePayloadLax{id} value with\n  | none => simp [hl] at h\n  | some found =>\n" ++
  s!"    simp only [hl] at h\n    by_cases hs : AeneasScalar.sameValue (encodeRecord{id} found) value = true\n" ++
  s!"    · simp [hs] at h; subst h; exact AeneasScalar.sameValue_eq _ _ hs\n    · simp [hs] at h\n" ++
  s!"#print axioms decodePayload{id}_roundtrip\n#print axioms decodePayload{id}_sound\n"

private def codecDefinitions (records : Array RecordInfo) (readyIds : List Nat := [])
    (signedCopy : Option Nat := none) : IO String := do
  let mut emitted := readyIds
  let mut code := ""
  while emitted.length < records.size do
    let before := emitted.length
    for id in [:records.size] do
      let record := records[id]!
      let ready := record.fields.all (fun f => match f.ty with | .record nested | .vector (.record nested) => emitted.contains nested | _ => true)
      if !emitted.contains id && ready && !record.variants.isEmpty then
        code := code ++ scalarPayloadCodec records id
        emitted := emitted ++ [id]
      else if !emitted.contains id && ready then
        let values := record.fields.toList.map (fun f => valueCtor f.ty ++ " (_root_." ++ f.projection.toString ++ " value)")
        let binder := if record.fields.isEmpty then "_value" else "value"
        let nominal := typeName records (.record id)
        let recordType := if signedCopy == some id then "(" ++ nominal ++ " I32)" else nominal
        code := code ++ s!"def encodeRecord{id} ({binder} : {recordType}) : Value := Value.record {id} [" ++ String.intercalate "," values ++ "]\n"
        emitted := emitted ++ [id]
    if emitted.length == before then throw (IO.userError "cyclic record codecs")
  return code
private def optionalRecordSimp : List String :=
  ["optionalRecordPayloadMatches", "optionalRecordFieldsMatch", "optionalRecordFieldMatches",
    "Nat.beq_refl", "Bool.true_and"]

private def nestedOptionalRecordSimp (codecs : List String) : List String :=
  ["AeneasScalar.optionalRecordVectorFits", "AeneasScalar.optionalRecordVectorFields",
     "optionalVectorElement", "decide_true", "encodeVector", "Bool.and_true"] ++ codecs

private def optionalRecordCodecDefinitions (records : Array RecordInfo) (ids : List Nat)
    (nested : Bool) : IO String := do
  let codecs := (List.range records.size).map fun id => s!"encodeRecord{id}"
  let mut code := ""
  for id in ids do
    let payloadType := typeName records (.record id)
    let fields ← match optionalShapes records nested id with
      | .ok shape => pure (optionalFieldsTerm shape)
      | .error error => throw (IO.userError error)
    let simpScope := if nested then
      "section\nattribute [local simp] " ++ String.intercalate " "
        (["evalOptionalRecord", s!"encodeOptionRecord{id}", "encodeOptionalRecord"] ++
          optionalRecordSimp ++ nestedOptionalRecordSimp codecs) ++ "\n"
      else ""
    let finish := if nested then "  cases value <;> simp\n" else "  cases value <;> rfl\n"
    code := code ++
      s!"def encodeOptionRecord{id} : Option {payloadType} → Value := encodeOptionalRecord {id} encodeRecord{id}\n" ++
      s!"theorem optional_record_none{id} : encodeOptionRecord{id} none = Value.optionalRecord {id} none := rfl\n" ++
      s!"theorem optional_record_some{id} (payload : {payloadType}) :\n" ++
      s!"  encodeOptionRecord{id} (some payload) = Value.optionalRecord {id} (some (encodeRecord{id} payload)) := rfl\n" ++
      simpScope ++ s!"theorem optional_record_match{id} " ++ "{α : Type} " ++
      s!"(value : Option {payloadType})\n" ++
      "    (present : Value → Aeneas.Std.Result α) (absent : Unit → Aeneas.Std.Result α) :\n" ++
      s!"  evalOptionalRecord {id} {fields} (some (encodeOptionRecord{id} value)) present absent =\n" ++
      s!"  Option.rec (motive := fun _ => Aeneas.Std.Result α) (absent ()) (fun payload => present (encodeRecord{id} payload)) value := by\n" ++
      finish ++ s!"#print axioms optional_record_match{id}\n" ++ (if nested then "end\n" else "")
  return code

private def flatPayloadDecoder (records : Array RecordInfo) (id : Nat) (payload : String) : IO String := do
  let (pattern,value) ← decodePattern records (.record id) "p"
  let ty := typeName records (.record id)
  return s!"def {payload} : Value → Option {ty}\n  | {pattern} => some {value}\n  | _ => none\n" ++
      s!"theorem {payload}_roundtrip (value : {ty}) : {payload} (encodeRecord{id} value) = some value := by cases value; rfl\n" ++
      s!"theorem {payload}_sound (value : Value) (row : {ty}) (decoded : {payload} value = some row) : encodeRecord{id} row = value := by\n" ++
      s!"  scalar_decoder_sound value decoded {payload}\n"

private def resultPayloadDecoders (records : Array RecordInfo) : IO String := do
  let mut code := ""
  for id in [:records.size] do
    let payload := s!"decodeResultPayload{id}"
    code := code ++ (← flatPayloadDecoder records id payload) ++
      s!"#print axioms {payload}_roundtrip\n#print axioms {payload}_sound\n"
  return code

private def optionalRecordDecoderDefinitions (records : Array RecordInfo) (ids : List Nat) : IO String := do
  let mut code := ""
  for id in ids do
    let payload := s!"decodeOptionalPayload{id}"
    let optional := optionalRecordDecoderName id
    let ty := typeName records (.record id)
    code := code ++ (← flatPayloadDecoder records id payload) ++
      s!"def {optional} : Value → Option (Option {ty}) := AeneasPrivateDecoders.decodeOptionalRecord {id} {payload}\n" ++
      s!"theorem {optional}_roundtrip (value : Option {ty}) : {optional} (encodeOptionRecord{id} value) = some value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeOptionalRecord_roundtrip {id} encodeRecord{id} {payload} {payload}_roundtrip value\n" ++
      s!"theorem {optional}_sound (value : Value) (item : Option {ty}) (decoded : {optional} value = some item) : encodeOptionRecord{id} item = value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeOptionalRecord_sound {id} encodeRecord{id} {payload} {payload}_sound value item decoded\n" ++
      s!"#print axioms {optional}_roundtrip\n#print axioms {optional}_sound\n"
  return code

private def enumCodecDefinitions (enums : Array EnumInfo) (literalTags : Bool := false) : String := Id.run do
  let mut code := ""
  for id in [:enums.size] do
    let info := enums[id]!
    code := code ++ s!"abbrev EnumType{id} := _root_.{info.declName}\n" ++
      s!"def encodeEnum{id} (value : EnumType{id}) : Value := Value.enumeration {id} " ++
      s!"(@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer} value)\n" ++
      s!"def readEnum{id} (value : EnumType{id}) : U32 := " ++
      s!"@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer} value\n" ++
      s!"theorem enum_tag{id} (value : EnumType{id}) : evalEnumTag {id} (encodeEnum{id} value) = some (Value.uint (readEnum{id} value)) := by simp [evalEnumTag, encodeEnum{id}, readEnum{id}]\n" ++
      (if literalTags then
        s!"theorem enum_tag_literal{id} (tag : U32) : evalEnumTag {id} (Value.enumeration {id} tag) = some (Value.uint tag) := by simp [evalEnumTag]\n"
      else "")
    for index in [:info.constructors.size] do
      let (constructor,tag) := info.constructors[index]!
      code := code ++ s!"def enumSource{id}_{tag} : EnumType{id} := _root_.{constructor}\n" ++
        s!"theorem enum_observe{id}_{index} : encodeEnum{id} _root_.{constructor} = Value.enumeration {id} (U32.ofNatCore {tag} (by decide)) := by rfl\n" ++
        s!"#print axioms enum_observe{id}_{index}\n"
  return code
private def enumResultCodecDefinitions (enums : Array EnumInfo) : String :=
  String.join (enums.toList.zipIdx.map fun (info,id) =>
    let tags := info.constructors.toList.map Prod.snd
    s!"def encodeEnumResult{id} : Aeneas.Std.core.result.Result EnumType{id} Unit → Value := " ++
    s!"AeneasScalar.encodeEnumResult {id} (@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer})\n" ++
    s!"theorem encodeEnumOk{id} (value : EnumType{id}) : encodeEnumResult{id} (.Ok value) = " ++
    s!"(match encodeEnum{id} value with | .enumeration _ tag => Value.enumResult {id} (some tag) | _ => Value.enumResult {id} none) := rfl\n" ++
    s!"theorem encodeEnumErr{id} (value : Unit) : encodeEnumResult{id} (.Err value) = Value.enumResult {id} none := rfl\n" ++
    s!"theorem enum_result_match{id} (value : Aeneas.Std.core.result.Result EnumType{id} Unit) " ++
    "(yes : Value → Aeneas.Std.Result Value) (no : Unit → Aeneas.Std.Result Value) :\n" ++
    s!"  evalEnumResult {id} {repr tags} (some (encodeEnumResult{id} value)) yes no =\n" ++
    s!"  value.casesOn (fun payload => yes (encodeEnum{id} payload)) (fun _ => no ()) := by\n" ++
    "  cases value with\n  | Ok payload => cases payload <;> rfl\n  | Err error => cases error; rfl\n" ++
    s!"#print axioms enum_result_match{id}\n")

private def enumMatchDefinitions (enums : Array EnumInfo) : String :=
  String.join (enums.toList.zipIdx.map fun (info,id) =>
    let arms := (List.range info.constructors.size).map (fun i => s!"arm{i}")
    let args := String.intercalate " " arms
    let table := info.constructors.toList.zip arms |>.map fun ((_, tag), arm) => s!"({tag}, {arm})"
    let recursor := s!"_root_.{info.declName}.rec"
    let effect := "Aeneas.Std.Result"
    s!"theorem enum_match{id} (value : EnumType{id}) ({args} : Unit → {effect} Value) :\n" ++
    s!"  evalEnumMatch {id} (some (encodeEnum{id} value)) [" ++ String.intercalate ", " table ++ "] =\n" ++
    s!"  {recursor} (motive := fun _ => {effect} Value) " ++
      String.intercalate " " (arms.map (fun arm => s!"({arm} ())")) ++ " value := by cases value <;> rfl\n" ++
    s!"#print axioms enum_match{id}\n" ++
    s!"theorem bind_enum_match{id} " ++ "{α β : Type} " ++
    s!"(value : EnumType{id}) ({args} : {effect} α) (next : α → {effect} β) :\n" ++
    s!"  Aeneas.Std.bind ({recursor} (motive := fun _ => {effect} α) {args} value) next =\n" ++
    s!"  {recursor} (motive := fun _ => {effect} β) " ++
      String.intercalate " " (arms.map (fun arm => s!"(Aeneas.Std.bind {arm} next)")) ++ " value := by cases value <;> rfl\n")

private def privateEnumDefinitions (enums : Array EnumInfo) (decoded : List Nat) : String := Id.run do
  let mut code := ""
  for id in decoded do
    let info := enums[id]!
    let label := enumDecoderName id
    let table := label ++ "Table"
    let rows := info.constructors.toList.map fun (ctor,tag) =>
      s!"(U32.ofNatCore {tag} (by decide), _root_.{ctor})"
    let indices := List.range rows.length
    code := code ++ s!"def {table} : List (U32 × EnumType{id}) := [" ++ String.intercalate "," rows ++ "]\n" ++
      s!"def {label} : Value → Option EnumType{id} := AeneasPrivateDecoders.decodeEnum {id} {table}\n" ++
      String.join (info.constructors.toList.zipIdx.map fun ((ctor, tag), index) =>
        s!"theorem {enumLiteralDecoderName id index} : {label} (Value.enumeration {id} " ++
        s!"(U32.ofNatCore {tag} (by decide))) = some _root_.{ctor} := by rfl\n") ++
      s!"theorem {label}_roundtrip (item : EnumType{id}) :\n  {label} (encodeEnum{id} item) = some item := by\n  cases item\n" ++
      String.join (indices.map fun i =>
        s!"  · rw [enum_observe{id}_{i}]\n    exact {enumLiteralDecoderName id i}\n") ++
      s!"theorem {label}_sound (value : Value) (item : EnumType{id}) (decoded : {label} value = some item) :\n" ++
      s!"  encodeEnum{id} item = value := by\n  apply AeneasPrivateDecoders.decodeEnum_sound {id} {table} encodeEnum{id} _ value item decoded\n" ++
      s!"  intro row member\n  simp only [{table}, List.mem_cons, List.not_mem_nil, or_false] at member\n" ++
      "  rcases member with " ++ String.intercalate " | " (indices.map (fun _ => "rfl")) ++ "\n" ++
      String.join (indices.map fun i => s!"  · exact enum_observe{id}_{i}\n") ++
      s!"#print axioms {label}_roundtrip\n#print axioms {label}_sound\n"
  return code

private def enumLayoutTerms (enums : Array EnumInfo) : String :=
  "[" ++ String.intercalate "," (enums.toList.map (fun info =>
    "(" ++ reprStr info.declName.toString ++ ",[" ++
      String.intercalate "," (info.constructors.toList.map (fun row => toString row.2)) ++ "])")) ++ "]"

private def layoutTerms (records : Array RecordInfo) : String :=
  "[" ++ String.intercalate "," (records.toList.map (fun r => "(" ++ reprStr r.declName.toString ++ ",[" ++
    String.intercalate "," (r.fields.toList.map (fun f => "(" ++ reprStr f.label ++ "," ++ typeTerm f.ty ++ ")")) ++ "])")) ++ "]"

private partial def hasProduct (records : Array RecordInfo) (ty : Scalar) (fuel := 257) : Bool :=
  if fuel == 0 then true else
  match ty with
  | .record id => records[id]!.product || records[id]!.fields.any (fun field => hasProduct records field.ty (fuel-1))
  | .vector (.record id) => hasProduct records (.record id) (fuel-1)
  | _ => false

private partial def needsZeroCases (records : Array RecordInfo) (ty : Scalar) (fuel := 256) : Bool :=
  if fuel == 0 then false else match ty with
  | .record id => records[id]!.fields.isEmpty || records[id]!.fields.any (fun f => needsZeroCases records f.ty (fuel-1))
  | _ => false
private partial def calleeProof (records : Array RecordInfo) (bindings : List (Scalar × String))
    (indent := 2) (finish := "rfl\n") : String :=
  let pad := String.ofList (List.replicate indent ' ')
  match bindings with
  | [] => pad ++ finish
  | (ty,stem) :: rest =>
    if !needsZeroCases records ty then calleeProof records rest indent finish else
    match ty with
    | .record id =>
      let record := records[id]!
      if record.fields.isEmpty then pad ++ "cases " ++ stem ++ "\n" ++ calleeProof records rest indent finish else
      let fields := record.fields.toList.zipIdx.map (fun (field,index) => (field.ty,s!"{stem}f{index}"))
      pad ++ "cases " ++ stem ++ " with\n" ++ pad ++ "| " ++ record.ctor.getString! ++ " " ++
        String.intercalate " " (fields.map Prod.snd) ++ " =>\n" ++ calleeProof records (fields ++ rest) (indent+2) finish
    | _ => calleeProof records rest indent finish

private def privateVectorDefinitions (records : Array RecordInfo) (elements : List VectorElement)
    (expanded hosted : Bool) (optional : List VectorElement) : IO String := do
  -- Only the outer codec occurs in the caller proof. Expand dependencies
  -- here, so its definition can use the previously checked row codec.
  let ordered := (elements.flatMap fun element => match elementScalar element with
    | .vector inner => [inner, element]
    | _ => [element]).eraseDups
  let mut code := ""
  for element in ordered do
    let ty := elementScalar element
    let label := vectorDecoderName element
    let encoder := elementValueCtor element
    let elementType := typeName records ty
    let vectorType := typeName records (.vector element)
    let term := elementTerm element
    -- Decode the selected row with the already proved inner vector codec.
    let checkedElement := match ty with
      | .vector inner => vectorDecoderName inner
      | _ => label ++ "Element"
    unless ty matches .vector _ do
      let (pattern, value) ← decodePattern records ty "item"
      code := code ++
        s!"def {checkedElement} : Value → Option {elementType}\n  | {pattern} => some {value}\n  | _ => none\n" ++
        s!"theorem {checkedElement}_roundtrip (item : {elementType}) :\n  {checkedElement} ({encoder} item) = some item := by\n" ++
          calleeProof records [(ty,"item")] ++
        s!"theorem {checkedElement}_sound (value : Value) (item : {elementType}) (decoded : {checkedElement} value = some item) :\n" ++
        s!"  {encoder} item = value := by\n  scalar_decoder_sound value decoded {checkedElement}\n"
    code := code ++
      s!"def {label} : Value → Option {vectorType} := AeneasPrivateDecoders.decodeVector {term} {checkedElement}\n" ++
      s!"theorem {label}_roundtrip (vec : {vectorType}) :\n  {label} (encodeVector {term} {encoder} vec) = some vec :=\n" ++
      s!"  AeneasPrivateDecoders.decodeVector_roundtrip {term} {encoder} {checkedElement} {checkedElement}_roundtrip vec\n" ++
      s!"theorem {label}_sound (value : Value) (vec : {vectorType}) (decoded : {label} value = some vec) :\n" ++
      s!"  encodeVector {term} {encoder} vec = value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeVector_sound {term} {encoder} {checkedElement} {checkedElement}_sound value vec decoded\n" ++
      s!"#print axioms {label}_roundtrip\n#print axioms {label}_sound\n"
    if optional.contains element then
      let opt := label ++ "Option"
      let encoded := valueCtor (.option (.vector element))
      code := code ++
        s!"def {opt} : Value → Option (Option {vectorType}) := AeneasPrivateDecoders.decodeMaybe {label}\n" ++
        s!"theorem {opt}_roundtrip (item : Option {vectorType}) : {opt} ({encoded} item) = some item :=\n" ++
        s!"  AeneasPrivateDecoders.decodeMaybe_roundtrip (encodeVector {term} {encoder}) {label} {label}_roundtrip item\n" ++
        s!"theorem {opt}_sound (value : Value) (item : Option {vectorType}) (decoded : {opt} value = some item) :\n" ++
        s!"  {encoded} item = value :=\n" ++
        s!"  AeneasPrivateDecoders.decodeMaybe_sound (encodeVector {term} {encoder}) {label} {label}_sound value item decoded\n" ++
        s!"#print axioms {opt}_roundtrip\n#print axioms {opt}_sound\n"
    if hosted then
      code := code ++ s!"theorem {label}_empty : {label} (.vector {term} []) = some (Aeneas.Std.alloc.vec.Vec.new {elementType}) := by\n" ++
        s!"  rw [← AeneasScalar.encodeVector_new {term} {encoder}]\n" ++
        s!"  exact {label}_roundtrip (Aeneas.Std.alloc.vec.Vec.new {elementType})\n"
    if expanded then
      code := code ++ s!"theorem {label}_roundtrip_mapped (vec : {vectorType}) :\n" ++
        s!"  {label} (Value.vector {term} (vec.val.map {encoder})) = some vec :=\n" ++
        s!"  {label}_roundtrip vec\n"
  return code

-- Each encoder application is checked against its literal bytes once. Parent
-- witnesses rewrite child equalities instead of normalizing their IR again.
private structure EncodingState where
  next : Nat := 0
  code : String := ""
private def longStrLiteralProof (text : String) : String := Id.run do
  let chars := text.toList.toArray
  let chunkSize := 32
  let chunks := (List.range ((chars.size + chunkSize - 1) / chunkSize)).map fun n =>
    String.ofList (chars.extract (n * chunkSize) ((n + 1) * chunkSize)).toList
  let parts := "[" ++ String.intercalate "," (chunks.map quotedLiteral) ++ "]"
  let mut lemmas := []
  let mut proof := "by\n  have textParts : " ++ quotedLiteral text ++ " = String.join " ++ parts ++
    " := by decide +kernel\n"
  for (chunk, index) in chunks.eraseDups.zipIdx do
    let lemmaName := s!"literalPart{index}"
    let body := String.intercalate "," (chunk.toByteArray.toList.map (fun byte => toString byte.toNat))
    proof := proof ++ "  have " ++ lemmaName ++ " : utf8DecimalBody " ++ quotedLiteral chunk ++ " = " ++
      quotedLiteral body ++ " := by decide +kernel\n"
    lemmas := lemmaName :: lemmas
  return proof ++ "  have joined := utf8DecimalBody_join " ++ parts ++ " (by decide +kernel)\n" ++
    "  rw [encodeExpr_strLiteral_bytes, textParts]\n  byte_node encodeStrLiteral_body [" ++
    String.intercalate "," ("joined" :: lemmas.reverse) ++ "]\n"

private def byteWitness (lhs bytes rule : String) (children : List String)
    (literalProof : Option String := none) : StateM EncodingState String := do
  let currentState : EncodingState ← get
  let witnessName := s!"bytes_chunk{currentState.next}"
  let proofText := literalProof.getD <| match rule with
    | "" => "by rfl\n"
    | "encodeExpr_strLiteral_bytes" => "by\n  rw [encodeExpr_strLiteral_bytes]\n  decide +kernel\n"
    | _ => "by\n  byte_node " ++ rule ++ " [" ++ String.intercalate "," children ++ "]\n"
  set ({ next := currentState.next+1, code := currentState.code ++ s!"theorem {witnessName} : {lhs} = {stringTerm bytes} := {proofText}" } : EncodingState)
  return witnessName
private partial def bytesExpr (e : ScalarExpr) : StateM EncodingState String := do
  let (rule, children) ← match e with
    | .equal a b => pure ("encodeExpr_equal_bytes", [← bytesExpr a, ← bytesExpr b])
    | .different a b => pure ("encodeExpr_different_bytes", [← bytesExpr a, ← bytesExpr b])
    | .less a b => pure ("encodeExpr_less_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greater a b => pure ("encodeExpr_greater_bytes", [← bytesExpr a, ← bytesExpr b])
    | .lessEqual a b => pure ("encodeExpr_lessEqual_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greaterEqual a b => pure ("encodeExpr_greaterEqual_bytes", [← bytesExpr a, ← bytesExpr b])
    | .cast _ value => pure ("encodeExpr_cast_bytes", [← bytesExpr value])
    | .narrowLong _ value => pure ("encodeExpr_narrowLong_bytes", [← bytesExpr value])
    | .byteSliceLength slice => pure ("encodeExpr_byteSliceLength_bytes", [← bytesExpr slice])
    | .vectorLength _ vector => pure ("encodeExpr_vectorLength_bytes", [← bytesExpr vector])
    | .optionalU32Some value => pure ("encodeExpr_optionalU32Some_bytes", [← bytesExpr value])
    | .optionalRecordSome _ _ value => pure ("encodeExpr_optionalRecordSome_bytes", [← bytesExpr value])
    | .enumResultOk _ value => pure ("encodeExpr_enumResultOk_bytes", [← bytesExpr value])
    | .enumTag _ value => pure ("encodeExpr_enumTag_bytes", [← bytesExpr value])
    | .strLiteral .. => pure ("encodeExpr_strLiteral_bytes", [])
    | .not a => pure ("encodeExpr_not_bytes", [← bytesExpr a])
    | .field _ _ base => pure ("encodeExpr_field_bytes", [← bytesExpr base])
    | .record _ fields => pure ("encodeExpr_record_bytes", ← fields.mapM bytesExpr)
    | .some value => pure ("encodeExpr_some_bytes", [← bytesExpr value])
    | .word _ a b => pure ("encodeExpr_word_bytes", [← bytesExpr a, ← bytesExpr b])
    | .checked _ a b => pure ("encodeExpr_checked_bytes", [← bytesExpr a, ← bytesExpr b])
    | .wrap _ a b => pure ("encodeExpr_wrap_bytes", [← bytesExpr a, ← bytesExpr b])
    | .complement a => pure ("encodeExpr_complement_bytes", [← bytesExpr a])
    | .longCmp _ a b => pure ("encodeExpr_longCmp_bytes", [← bytesExpr a, ← bytesExpr b])
    | .resultOk _ value => pure ("encodeExpr_resultOk_bytes", [← bytesExpr value])
    | .resultErr _ value => pure ("encodeExpr_resultErr_bytes", [← bytesExpr value])
    | _ => pure ("", [])
  let literalProof := match e with
    | .strLiteral text _ => if compactLiteral text then some (longStrLiteralProof text) else none
    | _ => none
  byteWitness ("encodeExpr " ++ termExpr e) (encodeExpr e) rule children literalProof
private def bytesCondition (condition : Condition) : StateM EncodingState String := do
  let (rule,children) ← match condition with
    | .atom e => pure ("encodeCondition_atom_bytes", [← bytesExpr e])
    | .less a b => pure ("encodeCondition_less_bytes", [← bytesExpr a, ← bytesExpr b])
    | .greater a b => pure ("encodeCondition_greater_bytes", [← bytesExpr a, ← bytesExpr b])
  byteWitness ("encodeCondition " ++ termCondition condition) (encodeCondition condition) rule children
mutual
private partial def bytesTree (tree : Tree) : StateM EncodingState String := do
  let (rule,children) ← match tree with
    | .ret e => pure ("encode_ret_bytes", [← bytesExpr e])
    | .arithmetic _ a b => pure ("encode_arithmetic_bytes", [← bytesExpr a, ← bytesExpr b])
    | .negate a => pure ("encode_negate_bytes", [← bytesExpr a])
    | .shift _ a b => pure ("encode_shift_bytes", [← bytesExpr a, ← bytesExpr b])
    | .add a b => pure ("encode_add_bytes", [← bytesExpr a, ← bytesExpr b])
    | .signedRem a b => pure ("encode_signedRem_bytes", [← bytesExpr a, ← bytesExpr b])
    | .trySignedRem a b => pure ("encode_trySignedRem_bytes", [← bytesExpr a, ← bytesExpr b])
    | .sub a b => pure ("encode_sub_bytes", [← bytesExpr a, ← bytesExpr b])
    | .div a b => pure ("encode_div_bytes", [← bytesExpr a, ← bytesExpr b])
    | .rem a b => pure ("encode_rem_bytes", [← bytesExpr a, ← bytesExpr b])
    | .mul a b => pure ("encode_mul_bytes", [← bytesExpr a, ← bytesExpr b])
    | .vectorIndex _ vector index => pure ("encode_vectorIndex_bytes", [← bytesExpr vector, ← bytesExpr index])
    | .vectorRemoveFront _ _ vector => pure ("encode_vectorRemoveFront_bytes", [← bytesExpr vector])
    | .vectorAppend _ vector value => pure ("encode_vectorAppend_bytes", [← bytesExpr vector, ← bytesExpr value])
    | .text (.replace needle n value v) operand =>
      pure ("encode_replace_bytes", [← bytesExpr (.strLiteral needle n),
        ← bytesExpr (.strLiteral value v), ← bytesExpr operand])
    | .text _ operand => pure ("encode_text_bytes", [← bytesExpr operand])
    | .wordArrayGet values index =>
      pure ("encode_wordArrayGet_bytes", (← values.mapM bytesExpr) ++ [← bytesExpr index])
    | .byteSliceGet slice index => pure ("encode_byteSliceGet_bytes", [← bytesExpr slice, ← bytesExpr index])
    | .branch condition yes no => pure ("encode_branch_bytes", [← bytesCondition condition, ← bytesTree yes, ← bytesTree no])
    | .matchEnum _ subject arms =>
      pure ("encode_matchEnum_bytes", [← bytesExpr subject, ← bytesEnumArms arms])
    | .matchEnumResult _ _ subject ok err =>
      pure ("encode_matchEnumResult_bytes", [← bytesExpr subject, ← bytesTree ok, ← bytesTree err])
    | .matchOptionalU32 subject present absent =>
      pure ("encode_matchOptionalU32_bytes", [← bytesExpr subject, ← bytesTree present, ← bytesTree absent])
    | .matchOptionalRecord _ _ subject present absent =>
      pure ("encode_matchOptionalRecord_bytes", [← bytesExpr subject, ← bytesTree present, ← bytesTree absent])
    | .bind _ value body => pure ("encode_bind_bytes", [← bytesTree value, ← bytesTree body])
    | .call _ arguments => pure ("encode_call_bytes", ← arguments.mapM bytesExpr)
    | .loop _ _ initial body => pure ("encode_loop_bytes", (← initial.mapM bytesExpr) ++ [← bytesStep body])
    | .matchOption subject no yes => pure ("encode_matchOption_bytes", [← bytesExpr subject, ← bytesTree no, ← bytesTree yes])
    | .matchResult subject ok err => pure ("encode_matchResult_bytes", [← bytesExpr subject, ← bytesTree ok, ← bytesTree err])
    | .byteArith _ a b => pure ("encode_byteArith_bytes", [← bytesExpr a, ← bytesExpr b])
    | .longArith _ a b => pure ("encode_longArith_bytes", [← bytesExpr a, ← bytesExpr b])
    | .format _ args => pure ("encode_format_bytes", ← args.mapM bytesExpr)
    | .parseOr _ text fb => pure ("encode_parseOr_bytes", [← bytesExpr text, ← bytesExpr fb])
    | .vectorList _ values => pure ("encode_vectorList_bytes", ← values.mapM bytesExpr)
    | .vectorRepeat _ value count => pure ("encode_vectorRepeat_bytes", [← bytesExpr value, ← bytesExpr count])
    | .stringEdit _ target operand => pure ("encode_stringEdit_bytes", [← bytesExpr target, ← bytesExpr operand])
    | _ => pure ("", [])
  byteWitness ("encode " ++ term tree) (encode tree) rule children

private partial def bytesStep (step : LoopStep) : StateM EncodingState String := do
  let (rule,children) ← match step with
    | .cont values => pure ("encodeStep_cont_bytes", ← values.mapM bytesExpr)
    | .done value => pure ("encodeStep_done_bytes", [← bytesExpr value])
    | .branch condition yes no => pure ("encodeStep_branch_bytes", [← bytesCondition condition, ← bytesStep yes, ← bytesStep no])
    | .matchOptionalRecord _ _ subject present absent =>
      pure ("encodeStep_matchOptionalRecord_bytes", [← bytesExpr subject, ← bytesStep present, ← bytesStep absent])
    | .bind _ value body => pure ("encodeStep_bind_bytes", [← bytesTree value, ← bytesStep body])
    | _ => pure ("", [])
  byteWitness ("encodeStep " ++ termStep step) (encodeStep step) rule children

private partial def bytesEnumArms (arms : List (Nat × Tree)) : StateM EncodingState String := do
  let (rule, children) ← match arms with
    | [] => pure ("", [])
    | (_, arm) :: rest => pure ("encodeEnumArms_cons_bytes", [← bytesTree arm, ← bytesEnumArms rest])
  byteWitness ("encodeEnumArms [" ++ String.intercalate "," (termEnumArms arms) ++ "]")
    (encodeEnumArms arms) rule children
end

-- These strings are untrusted proof proposals. Only the separately checked
-- certificate admits a document; reification or successful printing is not a
-- source-equivalence argument.
private def SourceLoopShape.typeText (records : Array RecordInfo) : SourceLoopShape → String
  | .leaf _ ty => typeName records ty
  | .pair _ left right => "(" ++ left.typeText records ++ " × " ++ right.typeText records ++ ")"
private def SourceLoopShape.packText (shape : SourceLoopShape) (values : List String)
    (offset := 0) : String × Nat :=
  match shape with
  | .leaf _ _ => (values[offset]!, offset+1)
  | .pair _ left right =>
    let (a, offset) := left.packText values offset
    let (b, offset) := right.packText values offset
    ("(" ++ a ++ "," ++ b ++ ")", offset)
private partial def sourceOperand (records : Array RecordInfo) (params locals : List String) : ScalarExpr → String
  | .unit => "()"
  | .vectorEmpty element => "(Aeneas.Std.alloc.vec.Vec.new " ++ typeName records (elementScalar element) ++ ")"
  | .enumLiteral id tag => s!"enumSource{id}_{tag.val}"
  | .enumTag id value => s!"(readEnum{id} {sourceOperand records params locals value})"
  | .optionalU32None => "(none : Option U32)"
  | .optionalU32Some value => "(some " ++ sourceOperand records params locals value ++ ")"
  | .optionalRecordNone id => "(none : " ++ typeName records (.optionalRecord id) ++ ")"
  | .optionalRecordSome _ _ value => "(some " ++ sourceOperand records params locals value ++ ")"
  | .enumResultOk id value => "(Aeneas.Std.core.result.Result.Ok " ++
      sourceOperand records params locals value ++ " : " ++ typeName records (.enumResult id) ++ ")"
  | .enumResultErr id => "(Aeneas.Std.core.result.Result.Err () : " ++ typeName records (.enumResult id) ++ ")"
  | .param i => params[i]!
  | .local i => locals[i]!
  | .literal n => s!"({n.val}#u32)"
  | .word op a b =>
    let syntaxOp := match op with | .and => " &&& " | .or => " ||| " | .xor => " ^^^ "
    "(" ++ sourceOperand records params locals a ++ syntaxOp ++ sourceOperand records params locals b ++ ")"
  | .checked op a b => "((" ++ sourceOperand records params locals a ++ ")." ++ op.tag ++
    " " ++ sourceOperand records params locals b ++ ")"
  | .wrap op a b => "((" ++ sourceOperand records params locals a ++ ")." ++ op.tag ++
    " " ++ sourceOperand records params locals b ++ ")"
  | .complement a => "(~~~" ++ sourceOperand records params locals a ++ ")"
  | .signedLiteral n _ => s!"(({n})#i32)"
  | .byteLiteral n => s!"({n.val}#u8)"
  | .byteSliceLength slice => "(Aeneas.Std.Slice.len " ++ sourceOperand records params locals slice ++ ")"
  | .vectorLength _ vector => "(Aeneas.Std.alloc.vec.Vec.len " ++ sourceOperand records params locals vector ++ ")"
  | .cast target value | .narrowLong target value =>
    "(Aeneas.Std.UScalar.cast " ++ (match target with
      | .u8 => ".U8" | .u32 => ".U32" | .u64 => ".U64" | .usize => ".Usize" | _ => "unsupported") ++
      " " ++ sourceOperand records params locals value ++ ")"
  | .boolean b => if b then "true" else "false"
  | .equal a b => "(" ++ sourceOperand records params locals a ++ " == " ++ sourceOperand records params locals b ++ ")"
  | .different a b => "(" ++ sourceOperand records params locals a ++ " != " ++ sourceOperand records params locals b ++ ")"
  | .less a b => "(decide (" ++ sourceOperand records params locals a ++ " < " ++ sourceOperand records params locals b ++ "))"
  | .greater a b => "(decide (" ++ sourceOperand records params locals a ++ " > " ++ sourceOperand records params locals b ++ "))"
  | .lessEqual a b => "(decide (" ++ sourceOperand records params locals a ++ " ≤ " ++ sourceOperand records params locals b ++ "))"
  | .greaterEqual a b => "(decide (" ++ sourceOperand records params locals a ++ " ≥ " ++ sourceOperand records params locals b ++ "))"
  | .not value => "(!" ++ sourceOperand records params locals value ++ ")"
  | .record id fields => "(_root_." ++ records[id]!.ctor.toString ++ " " ++
      String.intercalate " " (fields.map (sourceOperand records params locals)) ++ ")"
  | .field id index base => "(_root_." ++ records[id]!.fields[index]!.projection.toString ++ " " ++ sourceOperand records params locals base ++ ")"
  | .none _ => "none"
  | .some value => "(some " ++ sourceOperand records params locals value ++ ")"
  | .resultOk _ value => "(Aeneas.Std.core.result.Result.Ok " ++ sourceOperand records params locals value ++ ")"
  | .resultErr _ value => "(Aeneas.Std.core.result.Result.Err " ++ sourceOperand records params locals value ++ ")"
  | .longLiteral n => s!"({n.val}#u64)"
  | .longCmp op a b => "(decide (" ++ sourceOperand records params locals a ++
      (match op with | .lt => " < " | .gt => " > " | .le => " ≤ " | .ge => " ≥ ") ++
      sourceOperand records params locals b ++ "))"
  | .strLiteral text _ => "(Aeneas.Std.toStr " ++ strLiteralArguments text ++ ")"

private def loopProofText (records : Array RecordInfo) (index : Nat) (parameters : List Scalar)
    (program source equation : String) (loopInfo : SourceLoopProof) (plan : ParameterPlan)
    (simps : List String) : IO String := do
  let suffix := toString index
  let stateName := "loopState" ++ suffix
  let sourceName := "loopSource" ++ suffix
  let decoder := "loopDecode" ++ suffix
  let names := parameters.zipIdx.map (fun (_,i) => s!"p{i}")
  let binders := parameters.zip names |>.map (fun (ty,stem) => s!"({stem} : {typeName records ty})")
  let binderText := String.intercalate " " binders
  let values := parameters.zip names |>.map (fun (ty,stem) => valueCtor ty ++ " " ++ stem)
  let params := "[" ++ String.intercalate "," values ++ "]"
  let locals := loopInfo.shape.types.zipIdx.map (fun (_,i) => s!"s{i}")
  let pattern := (loopInfo.shape.packText locals).1
  let stateType := loopInfo.shape.typeText records
  let packed := "[" ++ String.intercalate "," (loopInfo.shape.types.zip locals |>.map (fun (ty,stem) => valueCtor ty ++ " " ++ stem)) ++ "]"
  let sourceNames := names.map ("_" ++ ·)
  let sourceBinders := parameters.zip sourceNames |>.map (fun (ty,stem) => s!"({stem} : {typeName records ty})")
  let args := loopInfo.arguments.map (sourceOperand records sourceNames locals)
  let callback := sourceName ++ " " ++ String.intercalate " " names
  let initial := (loopInfo.shape.packText (loopInfo.initial.map (sourceOperand records names []))).1
  let encode := valueCtor loopInfo.result
  let decoded := plan.checks.foldr (fun check rest =>
    s!"(match {check.source} with | some {check.binder} => {rest} | none => none)") ("some " ++ plan.source)
  let finish := if plan.checks.isEmpty then "rfl\n" else
    "simp only [" ++ String.intercalate "," (decoder :: aggregateRoundtripRules [plan]) ++ "]\n"
  let soundRules := (plan.recordCodecs.map (fun id => s!"encodeRecord{id}")) ++
    (plan.checks.map (fun check => check.decoder ++ "_sound")).eraseDups
  let sound := if plan.checks.isEmpty then
      match loopInfo.result with
      | .record _ => "  scalar_decoder_sound value decoded " ++ decoder ++ "\n"
      | _ => "  cases value <;> simp_all [" ++ decoder ++ "]\n"
    else
      s!"  scalar_composite_decoder_sound value decoded {decoder} {plan.checks.length+1} [" ++
        String.intercalate "," soundRules ++ "]\n"
  let step := termStep loopInfo.step
  -- Binding patterns already pass every value to the checked decoder.
  let unmatched := if plan.patternIsBinding then "" else "  | _ => none\n"
  let definitions :=
    s!"def {stateName} (state : {stateType}) : List Value :=\n  match state with | {pattern} => {packed}\n" ++
    s!"noncomputable def {sourceName} " ++ String.intercalate " " sourceBinders ++ s!" : {stateType} → Result (ControlFlow {stateType} {typeName records loopInfo.result}) :=\n  fun {pattern} => _root_.{loopInfo.helper} " ++ String.intercalate " " args ++ "\n" ++
    s!"def {decoder} : Value → Option {typeName records loopInfo.result}\n  | {plan.pattern} => {decoded}\n" ++ unmatched ++
    s!"theorem {decoder}_roundtrip (value : {typeName records loopInfo.result}) : {decoder} ({encode} value) = some value := by\n" ++
      calleeProof records [(loopInfo.result,"value")] (finish := finish) ++
    s!"theorem {decoder}_sound (value : Value) (result : {typeName records loopInfo.result}) (decoded : {decoder} value = some result) : {encode} result = value := by\n" ++ sound ++
      (if plan.checks.isEmpty then "" else s!"#print axioms {decoder}_roundtrip\n#print axioms {decoder}_sound\n")
  let matcherCode := if loopInfo.matchers.isEmpty then "" else
    "  simp only [" ++ sourceName ++ "]\n  scalar_expand_matchers _root_." ++ loopInfo.helper.toString ++ "\n"
  let stepProof := s!"theorem loopStep_eq{index} {binderText} : ∀ current,\n" ++
    s!"  evalStepCalls calls {params} ([] ++ {stateName} current) {step} =\n" ++
    s!"    Aeneas.Std.bind ({callback} current) (fun outcome => .ok (AeneasLoopResult.mapControl {stateName} {encode} outcome)) := by\n" ++
    "  rintro " ++ (pattern.replace "(" "⟨" |>.replace ")" "⟩") ++ "\n" ++ matcherCode ++ "  scalar_finish [" ++
      String.intercalate "," ([stateName,sourceName,"_root_." ++ loopInfo.equation.toString,"evalStepCalls",
        "AeneasLoopResult.mapControl","Aeneas.Std.bind_assoc"] ++ simps) ++ "]\n"
  let proof := s!"theorem source_eq{index} {binderText} :\n  evalCalls calls {params} [] {program} =\n" ++
    s!"    (do return {encode} (← {source})) := by\n" ++
    "  conv_rhs => rw [_root_." ++ equation ++ "]\n" ++
    s!"  change evalCalls calls {params} [] {term (.loop loopInfo.result loopInfo.shape.types loopInfo.initial loopInfo.step)} = AeneasLoopResult.mapResult {encode} (Aeneas.Std.loop ({callback}) {initial})\n" ++
    s!"  exact AeneasFunctionalLoops.loop_source calls {params} [] {typeTerm loopInfo.result} [" ++
      String.intercalate "," (loopInfo.shape.types.map typeTerm) ++ "] [" ++ String.intercalate "," (loopInfo.initial.map termExpr) ++ "] " ++ step ++
    s!" {stateName} {encode} {decoder} {decoder}_roundtrip {decoder}_sound ({callback}) {initial} (by simp [evalArguments, evalExpr, {stateName}]) (loopStep_eq{index} " ++ String.intercalate " " names ++ ")\n" ++
    s!"#print axioms source_eq{index}\n"
  return definitions ++ stepProof ++ proof

-- Proof construction only; unclosed goals restore state before the original fallback.
private def sourceProofTactic (tree : Tree) (program : String) (simps : List String) (payloadTypes : List String := []) (ordered := false) : String :=
  let fallback := "  scalar_finish [" ++ String.intercalate "," simps ++ "]\n"
  -- Payload enums (and records holding them) are split by constructor,
  -- for parameters first and then under each shared source bind.
  if !payloadTypes.isEmpty then
    "  scalar_payload_finish [" ++ String.intercalate "," payloadTypes ++ "] [" ++ String.intercalate "," simps ++ "]\n" else
  -- `Ord::min`/`max`/`clamp` test the same order as the tree with other operands.
  if ordered then "  scalar_order_finish [" ++ String.intercalate "," simps ++ "]\n" else
  -- Source matches on options are split under the shared source bind.
  if hasOptionMatch tree then "  scalar_option_finish [" ++ String.intercalate "," simps ++ "]\n" else
  -- Source matches on results are split the same way.
  if hasResultMatch tree then "  scalar_result_finish [" ++ String.intercalate "," simps ++ "]\n" else
  match tree with
  | .ret _ => "  scalar_return_finish [" ++ program ++ "] [" ++ String.intercalate "," simps ++ "]\n"
  | _ => fallback

-- A proof-only envelope intentionally lies outside the Rust emitter's
-- Document schema. Its payload is the existing closed functional IR.
private def privateResultPrefix : String := "{\"private_aeneas_result\":"

-- Keep names separate from heterogeneous argument decoding. Their small
-- dispatch equalities can be used without unfolding any sibling decoder.
private def callDecoder (definition : String) (index : Nat) (callee : String)
    (parameters : List ParameterPlan) (result : Scalar) (target : Option String := none) : String :=
  let patterns := String.intercalate "," (parameters.map (·.pattern))
  let arguments := String.intercalate " " (parameters.map (·.source))
  let checks := (parameters.flatMap (·.checks)).map DecodeCheck.binding
  let unpack := if checks.isEmpty then " " else "\n    " ++ String.intercalate "\n    " checks ++ "\n    "
  definition ++ s!" callDecoder{index} : CallResolver\n  | " ++ reprStr callee ++
    ", [" ++ patterns ++ "] => do" ++ unpack ++
    "return " ++ valueCtor result ++ " (← " ++ target.getD ("_root_." ++ callee) ++ " " ++ arguments ++ ")\n" ++
    "  | _, _ => .fail .undef\n"

private def callDispatch (definition : String) (names : List String) : String :=
  "private def callNames : List String := [" ++ String.intercalate "," (names.map reprStr) ++ "]\n" ++
    "private " ++ definition ++ " callDecoders : Array CallResolver := #[" ++
    String.intercalate "," ((List.range names.length).map (fun index => s!"callDecoder{index}")) ++ "]\n" ++
    definition ++ " calls : CallResolver := fun calleeKey arguments =>\n" ++
    "  match (callNames.findIdx? (· == calleeKey)).bind (fun index => callDecoders[index]?) with\n" ++
    "  | some decode => decode calleeKey arguments\n  | none => .fail .undef\n" ++
    String.join (names.zipIdx.map fun (calleeName, index) =>
      s!"theorem calls_lookup{index} (args : List Value) : calls " ++ reprStr calleeName ++
      s!" args = callDecoder{index} " ++ reprStr calleeName ++ " args := by rfl\n")

-- A direct checked call is consumed immediately. A private match may
-- decode one Option, but that payload is never a public argument.
private def checkedFallback (ty : Scalar) : ScalarExpr → Bool
  | .literal _ => ty == .u32
  | .signedLiteral .. => ty == .i32
  | _ => false

private def checkedHandler (entry : ClosedDeclaration) : Bool :=
  match entry.parameters, entry.result, entry.tree with
  | [.option ty], result,
    .matchOption (.param 0) (.ret fallback) (.ret (.local 0)) =>
    result == ty && checkedFallback ty fallback
  | [.option ty], .bool,
    .matchOption (.param 0) (.ret (.boolean false)) (.ret (.boolean true)) =>
    ty == .u32 || ty == .i32
  | _, _, _ => false

-- Recognize only a single-parameter application of the linked
-- intrinsic. A raw axiom goes through the ordinary closed-call refusal.
-- The two definitions are unfolded again in the generated source proof.
private def linkedNegation (moduleName callee : Name) (wrapper : Expr) (checked : Bool) :
    MetaM (Option (Expr × List Name)) := do
  let .lam binder ty body .default := wrapper.consumeMData | return none
  let rhs := body.consumeMData
  let arg ← if checked then do
      if head rhs ``Bind.bind 6 then pure 4
      else if head rhs ``Aeneas.Std.bind 4 then pure 2
      else return none
    else pure 0
  let call := if checked then rhs.getAppArgs[arg]!.consumeMData else rhs
  let .const linked [] := call.getAppFn | return none
  unless call.getAppArgs.toList == [mkBVar 0] do return none
  let (suffix, model) ← if checked then do
      unless ty == mkConst ``Aeneas.Std.I32 do return none
      pure ("core.num.I32.checked_neg", `AeneasCheckedNeg.checkedWord)
    else if ty == mkConst ``Aeneas.Std.I32 then
      pure ("core.num.I32.wrapping_neg", `AeneasWrappingNeg.signedWord)
    else if ty == mkConst ``Aeneas.Std.U32 then
      pure ("core.num.U32.wrapping_neg", `AeneasWrappingNeg.unsignedWord)
    else return none
  unless linked == callee.getPrefix ++ suffix.toName do return none
  let info ← getConstInfo linked
  if let .axiomInfo _ := info then return none
  let refuse := if checked then "expected exact checked negation linkage" else "expected exact wrapping negation linkage"
  let .defnInfo aliasInfo := info | throwError refuse
  let env ← getEnv
  let some owner := env.getModuleIdxFor? linked | throwError refuse
  let some provider := env.getModuleIdxFor? model | throwError refuse
  unless env.header.moduleNames[owner.toNat]? == some moduleName &&
      env.header.moduleNames[provider.toNat]? == some model.getPrefix &&
      aliasInfo.levelParams.isEmpty && aliasInfo.value.consumeMData == mkConst model do
    throwError refuse
  let .defnInfo definition ← getConstInfo model | throwError refuse
  unless definition.levelParams.isEmpty && definition.type == aliasInfo.type do throwError refuse
  let replacement ← if checked then do
      let .lam _ _ value .default := definition.value.consumeMData | throwError refuse
      let args := rhs.getAppArgs.set! arg value
      pure (Expr.lam binder ty (mkAppN rhs.getAppFn args) .default)
    else pure definition.value
  return some (replacement, [linked, model])


private def checkedRoot (entry : ClosedDeclaration) (helpers : List ClosedDeclaration) : Bool := Id.run do
  if entry.parameters == [.i32] then
    let .bind (.option .i32) (.ret (.checked .sub (.signedLiteral n _) (.param 0)))
        (.call callee [.local 0]) := entry.tree | return false
    return n == 0 && helpers.any fun h => h.callee == callee &&
      h.parameters == [.option .i32] && h.result == entry.result && checkedHandler h
  let [ty, right] := entry.parameters | return false
  let .bind (.option payload) (.ret (.checked _ (.param 0) (.param 1))) tail := entry.tree
    | return false
  unless (ty == .u32 || ty == .i32) && right == ty && payload == ty do return false
  match tail with
  | .call callee [.local 0] =>
    return helpers.any fun h => h.callee == callee && h.parameters == [.option ty] &&
      h.result == entry.result && checkedHandler h
  | .matchOption (.local 0) (.ret fallback) present =>
    unless entry.result == ty && checkedFallback ty fallback do return false
    match present with
    | .ret (.local 1) => return true
    | .bind (.option inner) (.ret (.checked _ (.local 1) (.param 0)))
        (.matchOption (.local 2) (.ret other) (.ret (.local 3))) =>
      return inner == ty && checkedFallback ty other
    | _ => return false
  | _ => return false

-- An exported checked result must use its own payload width. A plain
-- companion may add a u32 constant using the normal fallible operation.
private def checkedReturn (entry : ClosedDeclaration) : Bool := Id.run do
  match entry.result, entry.parameters, entry.tree with
  | .option ty, [x, y], .ret (.checked _ (.param 0) (.param 1)) =>
    return (ty == .u32 || ty == .i32) && x == ty && y == ty
  | .option .u32, [.u32], .ret (.checked _ (.param 0) (.literal _))
  | .option .i32, [.i32], .ret (.checked _ (.param 0) (.signedLiteral ..))
  | .u32, [.u32], .add (.param 0) (.literal _) => return true
  | _, _, _ => return false

-- Use the decoder roundtrip for a forwarded Option. For a local match,
-- split the library return after unfolding the original declaration.
private def checkedProof (entry : ClosedDeclaration) (simps : List String) : String :=
  let finish := fun facts : List String => "scalar_finish [" ++
    String.intercalate "," (facts ++ ["evalChecked", "AeneasScalar.encodeOption"] ++ simps) ++ "]\n"
  match entry.tree with
  | .ret (.checked ..) | .add .. => "  " ++ finish []
  | .bind (.option ty) (.ret (.checked op ..)) tail =>
    let family := if ty == .u32 then "U32." else "I32."
    let split := "  cases first : " ++ family ++ op.tag ++ " p0 p1"
    match tail with
    | .call .. =>
      let roundtrip := if ty == .u32 then "AeneasPrivateDecoders.decodeWord_roundtrip"
        else "AeneasPrivateDecoders.decodeOptionalSigned_roundtrip"
      let rules := simps.filter (· != "AeneasScalar.encodeOption")
      "  scalar_finish [" ++ String.intercalate "," (["evalChecked", roundtrip] ++ rules) ++ "]\n"
    | .matchOption _ _ (.bind _ (.ret (.checked inner ..)) _) =>
      split ++ " with\n  | none => " ++ finish ["first"] ++
        "  | some y => cases nextResult : " ++ family ++ inner.tag ++ " y p0 <;> " ++
        finish ["first", "nextResult"]
    | _ => split ++ " <;> " ++ finish ["first"]
  | .matchOption (.param 0) (.matchOption (.param 1) ..) _ =>
    "  cases p0 <;> cases p1 <;> " ++ finish []
  | _ => "  cases p0 <;> " ++ finish []

-- A single operation may consume the original parameter pair in order,
-- or use a literal on the right of the parameter in the current slot.
private def wordStep (arity slot : Nat) (t : Tree) : Bool :=
  let binary := fun (a b : ScalarExpr) (shift : Bool) =>
    match a, b with
    | .param 0, .param 1 => arity == 2
    | .param i, .literal _ => i == slot && i < arity
    | .param i, .signedLiteral .. => shift && i == slot && i < arity
    | _, _ => false
  match t with
  | .shift _ a b => binary a b true
  | .arithmetic _ a b | .ret (.word _ a b) => binary a b false
  | _ => false

-- The order in the binds is observable if an earlier computation fails.
-- Only u32 locals can cross these steps. Both slots are consumed in order.
private def signedOffset (input : ScalarExpr) : Tree → Bool
  | .add operand (.signedLiteral ..) | .sub operand (.signedLiteral ..) =>
      match input, operand with
      | .param 0, .param 0 | .local 0, .local 0 => true
      | _, _ => false
  | _ => false

private def wordPipeline (entry : ClosedDeclaration) : Bool :=
  match entry.parameters, entry.result, entry.tree with
  | [.i32, .i32], .bool, .ret (.equal (.param 0) (.param 1))
  | [.i32, .i32], .bool, .ret (.less (.param 0) (.param 1))
  | [.i32, .i32], .bool, .ret (.lessEqual (.param 0) (.param 1))
  | [.i32, .i32], .i32, .add (.param 0) (.param 1)
  | [.i32, .i32], .i32, .sub (.param 0) (.param 1)
  | [.i32, .i32], .i32, .arithmetic .mul (.param 0) (.param 1)
  | [.i32, .i32], .i32, .arithmetic .div (.param 0) (.param 1) => true
  | [.i32], .i32, .bind .i32 first second =>
    signedOffset (.param 0) first && signedOffset (.local 0) second
  | [.u32], .bool, .bind .u32 step (.ret (.equal (.local 0) (.literal _))) =>
    wordStep 1 0 step
  | [.u32, .u32], .u32, .bind .u32 first (.bind .u32 second
      (.ret (.word _ (.local 0) (.local 1)))) =>
    wordStep 2 0 first && wordStep 2 1 second
  | [.u32], .u32, tree => wordStep 1 0 tree
  | [.u32, .u32], .u32, .arithmetic _ (.param 0) (.param 1) => true
  | _, _, _ => false

-- All tests read the same signed argument. A signed result may preserve that
-- argument. An unsigned classification needs a literal in every arm.
private def signedMatch (result : Scalar) : Tree → Bool
  | .branch (.atom (.equal (.param 0) (.signedLiteral ..))) (.ret value) tail =>
      match result, value with
      | .i32, .signedLiteral .. =>
        match tail with
        | .ret (.param 0) => true
        | _ => signedMatch result tail
      | .u32, .literal _ =>
        match tail with
        | .ret (.literal _) => true
        | _ => signedMatch result tail
      | _, _ => false
  | _ => false

private def wrappedMethod (e : ClosedDeclaration) : Bool :=
  (e.result == .u32 || e.result == .i32) && match e.tree with
  | .ret (.wrap op (.param 0) (.param 1)) => e.parameters == [e.result, op.rightType e.result]
  | .ret (.wrap .sub (.literal n) (.param 0)) => n.val == 0 && e.result == .u32 && e.parameters == [.u32]
  | .ret (.wrap .sub (.signedLiteral n _) (.param 0)) => n == 0 && e.result == .i32 && e.parameters == [.i32]
  | _ => false

private def checkedRemainder (e : ClosedDeclaration) : Bool :=
  e.parameters == [.i32,.i32] && e.result == .i32 && match e.tree with
  | .bind (.option .i32) (.trySignedRem (.param 0) (.param 1))
      (.matchOption (.local 0) (.ret (.signedLiteral ..)) (.ret (.local 1))) => true
  | _ => false

private def exportClosed (moduleText rootsText output certificate reference : String) (nominals : Array Name := #[]) (sourceEnv : Option Environment := none)
    (sourceTarget : Option AeneasSourceTarget.Header := none) (borrowedText := false)
    (vectorAppend := false) (privateProductResults := false) (privateVectors := false)
    (privateEnums := false) (privateOptionalU32 := false) (privateVectorLength := false)
    (privateEnumResult := false) (privateEnumMatch := false) (privateStrLiterals := false)
    (privateOptionalRecord := false) (privateOptionalU32Match := false) (privateVectorIndex := false)
    (privateNestedOptionalRecord := false)
    (requestedHosts : List RequestedHost := []) (hostWireRecords := false)
    (signedFields := false) (stringChoices := false) (promotedChoices := false)
    (ownedLiterals := false) (liveIndex := false)
    (liveUpdate := false) (mixedReads := false) (mixedUpdates := false) (borrowedWrites := false)
    (signedCasts := false) (optionValues := false) (recordOptions := false)
    (signedStores := false) (textStores := false) (wrappingStores := false) (livePair := false) (optionResults := false) (resultInputs := false)
    (textResults := false) (realReads := false) (frontRemoval := false)
    (scalarEnumMatch := false) (optionalTextHost := false) (hostedValues := false)
    (staticText := false) (freshRecords := false) (signedRem := false) (wordBits := false) (checkedWords := false) (optionInputs := false) (enumResults := false) (scalarResults := false)
    (inlineRecordCalls := false) (wordPayloads := false) (payloadReads := false) (payloadMaps := false)
    (payloadPairs := false) (payloadRecords := false) (nestedPayloads := false) (copyProjections := false) (signedCopyRecords := false)
    (enumHelpers := false) (taggedResults := false) (boundScalarResults := false)
    (closedInstances := false) (genericModule := false) (literalReplace := false) (decimalText := false) (textMaps := false) (formatText := false) (parseText := false) (vecMacro := false)
    (fixedDecisions32 := false) (byteControls := false) (normalizedRoot := false) (mutString := false) : IO UInt32 := do
  let methodGroup := wordBits && checkedWords && signedRem
  if hostWireRecords && requestedHosts.isEmpty then
    throw (IO.userError "host wire record lowering requires authorized host declarations")
  if !requestedHosts.isEmpty && sourceTarget.isNone then
    throw (IO.userError "functional hosts require 64-bit source target provenance")
  if privateVectorIndex && !privateProductResults then
    throw (IO.userError "private vector index requires --private-product-results")
  let privateVectorIndex := privateVectorIndex || liveIndex
  let privateVectors := privateVectors || liveIndex || liveUpdate
  if privateOptionalU32Match && !(privateOptionalU32 && privateProductResults) then
    throw (IO.userError "private optional u32 matching requires --private-optional-u32 and --private-product-results")
  if privateOptionalRecord && !privateProductResults then
    throw (IO.userError "private optional record requires --private-product-results")
  if privateStrLiterals && !(borrowedText && privateProductResults) then
    throw (IO.userError "private str literals require --borrowed-text and --private-product-results")
  let privateStrLiterals := privateStrLiterals || promotedChoices || ownedLiterals
  -- `--scalar-enum-match` admits field-less enum matches in a plain scalar unit,
  -- for the compact-control emitter and the generic checker.
  if privateEnumMatch && !privateProductResults && !scalarEnumMatch then
    throw (IO.userError "private enum match requires --private-product-results")
  if privateEnumResult && !privateProductResults then
    throw (IO.userError "private enum result requires --private-product-results")
  if privateVectorLength then
    unless privateProductResults do
      throw (IO.userError "private vector length requires --private-product-results")
    unless sourceTarget.isSome do
      throw (IO.userError "private vector length requires 64-bit source target provenance")
  unless !privateOptionalU32 || privateProductResults do
    throw (IO.userError "private optional u32 requires --private-product-results")
  let privateOptionalRecord := privateOptionalRecord || hostWireRecords || recordOptions
  let privateNestedOptionalRecord := privateNestedOptionalRecord || hostWireRecords
  let roots := rootsText.splitOn ","
  unless validName moduleText && !roots.isEmpty && roots.all validName && roots.eraseDups.length == roots.length do
    throw (IO.userError "invalid/duplicate closed scalar roots")
  let removeName ← if frontRemoval then do
    let root :: rest := roots | throw (IO.userError "expected one front removal")
    let [ns, _] := root.splitOn "." | throw (IO.userError "expected a root in its original namespace")
    for other in rest do
      let [owner, _] := other.splitOn "." | throw (IO.userError "expected a root in its original namespace")
      unless owner == ns do throw (IO.userError "expected a root in its original namespace")
    pure (some (ns ++ ".alloc.vec.Vec.remove").toName)
  else pure none
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  if let some remove := removeName then
    let some owner := env.getModuleIdxFor? remove | throw (IO.userError "missing Vec::remove")
    unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
      throw (IO.userError "Vec::remove binding is outside selected source module")
  let (((entries, hosted),state),_,_) ← ((do
    let mut pending := roots
    let mut entries : List ClosedDeclaration := []
    let mut hosted : List HostedSignature := []
    let mut index := 0
    while index < pending.length do
      if pending.length > 256 then throwError "functional function budget exceeded"
      let slotKey := pending[index]!
      let instanceSlot := (← get).instances.find? (·.key == slotKey)
      if index < roots.length && instanceSlot.isSome then
        throwError "an internal closed instance cannot be a source root"
      let callee := (instanceSlot.map (·.functionName)).getD slotKey.toName
      let environment ← getEnv
      let some owner := environment.getModuleIdxFor? callee | throwError "source declaration has no imported owner"
      unless environment.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throwError "callee is outside selected source module: {callee}"
      let info ← getConstInfo callee
      unless info.levelParams.isEmpty || realReads || instanceSlot.isSome do throwError "polymorphic source declaration"
      let some eqn ← getUnfoldEqnFor? callee (nonRec := true) |
        if privateOptionalRecord then throwError "source has no unfolding theorem: {callee}"
        else throwError "source has no unfolding theorem"
      -- For a first-order view of a higher-order borrow, require a
      -- kernel-checked equation in the same module. equationBody checks
      -- the left side against the original callee and every argument.
      -- The generated source proof rewrites by this very theorem.
      let eqn ← if normalizedRoot && index < roots.length then do
          let lemmaName := callee ++ `vetch_normalized
          let some here := environment.getModuleIdxFor? lemmaName
            | throwError "missing checked source normalization"
          unless here == owner do throwError "source normalization from another module"
          let .thmInfo normalizer ← getConstInfo lemmaName
            | throwError "source normalization must be a theorem"
          unless normalizer.levelParams.isEmpty do throwError "polymorphic source normalization"
          let axioms ← Lean.collectAxioms lemmaName
          unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
            throwError "source normalization contains an unsupported axiom"
          pure lemmaName
        else pure eqn
      let theoremInfo ← getConstInfo eqn
      let (body, signatureType) ← if let some slot := instanceSlot then do
        unless info.levelParams.length == 1 && theoremInfo.levelParams.length == 1 do
          throwError "expected a single-universe instance equation"
        let equation := theoremInfo.type.instantiateLevelParams theoremInfo.levelParams [.zero]
        let fn ← equationBody callee equation 0 [.zero]
        let specialized := slot.applyPrefix (mkConst callee [.zero])
        pure ((slot.applyPrefix fn).headBeta, ← inferType specialized)
      else if realReads then do
        -- This toolchain elaborates the unresolved F64 name as one implicit
        -- type binder. Instantiate its actual kernel equation. The concrete
        -- element and exact read are also mandatory in the Rust witness.
        unless info.levelParams.length == 1 && theoremInfo.levelParams.length == 1 do
          throwError "expected one implicit F64 type"
        let ty := info.type.instantiateLevelParams info.levelParams [.zero]
        let equation := theoremInfo.type.instantiateLevelParams theoremInfo.levelParams [.zero]
        let fn ← equationBody callee equation 0 [.zero]
        unless ← isDefEq (← inferType fn) ty do throwError "source unfolding signature mismatch"
        let .forallE binder sort rest .implicit := ty.consumeMData
          | throwError "expected one implicit F64 type"
        let .lam _ _ value .implicit := fn.consumeMData
          | throwError "expected implicit F64 equation"
        unless binder == `F64 && sort == mkSort (.succ .zero) do
          throwError "expected one implicit F64 type"
        let arg := mkConst ``UInt64
        pure (value.instantiate1 arg, rest.instantiate1 arg)
      else do
        pure (← equationBody callee theoremInfo.type, info.type)
      unless ← isDefEq (← inferType body) signatureType do throwError "source unfolding signature mismatch"
      let shape := if genericModule && index < roots.length then copyShape body else .other
      if signedCopyRecords || shape == .signedRecord then
        let id := (← getRecords).size
        unless (genericModule || (roots.length == 1 && id == 0)) &&
            requestedHosts.isEmpty && (← get).signedProduct.isNone && id < 256 do
          throwError "expected one direct signed Copy record"
        let (row, tree, helper) ← signedCopyRecord moduleText.toName body id
        unless !(← getRecords).any (·.declName == row.declName) do
          throwError "duplicate signed product layout"
        modify fun state => { state with records := state.records.push row, signedProduct := some id }
        entries := entries ++ [⟨callee.toString, [.i32, .i32], .record id, tree, eqn, [], [], none, some helper, []⟩]
        index := index + 1
        continue
      let project := copyProjections || shape == .projection
      let choice ← if project then some <$> copyProjection moduleText.toName body
        else if wordBits || genericModule then specializeCopyChoice moduleText.toName body else pure none
      let body := (choice.map Prod.fst).getD body
      let negation ← if wordBits || checkedWords then
          let linked ← linkedNegation moduleText.toName callee body checkedWords
          if methodGroup && linked.isNone then linkedNegation moduleText.toName callee body false
          else pure linked
        else pure none
      let (body, negationRules) := negation.getD (body, [])
      let (params,result,tree,loopInfo) ← declarationWithLoops moduleText.toName body signatureType
      -- `vec![]` is `Vec::new()`: the empty literal.
      let tree := if vecMacro then (match tree with | .ret (.vectorEmpty el) => .vectorList el [] | t => t) else tree
      if let some slot := instanceSlot then
        for child in (← get).instances do
          if child.functionName == slot.functionName && child.key != slot.key &&
              (callees tree).contains child.key then
            throwError "recursive call changed the selected closed instance"
      if project then
        unless loopInfo.isNone && [.u32, .bool].contains result && params == [result, result] &&
            (tree matches .ret (.param 0) | .ret (.param 1)) do
          throwError "expected a scalar Copy product projection"
      else if choice.isSome then
        unless loopInfo.isNone && [.u32, .i32, .bool].contains result &&
            params == [.bool, result, result] &&
            (tree matches .branch (.atom (.param 0)) (.ret (.param 1)) (.ret (.param 2))) do
          throwError "expected a direct scalar Copy choice"
      let mut matchers := []
      let mut textCalls := []
      for used in body.getUsedConstants do
        if (← getMatcherInfo? used).isSome then matchers := matchers ++ [used]
        if borrowedText && ((← borrowedTextCall used).isSome || (literalReplace && (← replacesText used))) then
          unless validName used.toString do throwError "invalid borrowed text source name"
          textCalls := textCalls ++ [used]
        -- Unfolded by the source proof like a text alias.
        if (← literalConst? used).isSome && validName used.toString then textCalls := textCalls ++ [used]
        if ordNames.contains used then textCalls := textCalls ++ [used]
        if [``Aeneas.Std.core.option.Option.unwrap, ``Aeneas.Std.core.option.Option.expect,
            ``Aeneas.Std.core.option.Option.unwrap_or].contains used then textCalls := textCalls ++ [used]
        if ← decimalLink used then textCalls := textCalls ++ [used] ++ decimalRules
        if textMaps then textCalls := textCalls ++ (← mapRules used)
        if formatText && formatNames.contains used then textCalls := textCalls ++ [used]
        if mutString && mutStringNames.contains used then textCalls := textCalls ++ [``AeneasScalar.evalStringEdit]
        if mutString && mutStringRules.contains used then textCalls := textCalls ++ [used]
      if formatText && body.getUsedConstants.any formatNames.contains then
        textCalls := textCalls ++ formatRules
      if parseText && body.getUsedConstants.any parseNames.contains then
        textCalls := textCalls ++ [``AeneasScalar.evalParseOr]
      if vecMacro then
        textCalls := textCalls ++ vecRules
      if choice.isSome && !matchers.isEmpty then
        throwError "expected a direct scalar Copy choice"
      let key := if instanceSlot.isSome then slotKey else callee.toString
      entries := entries ++ [⟨key, params, result, tree, eqn, matchers, textCalls, loopInfo, choice.map Prod.snd, negationRules⟩]
      for dependency in callees tree do
        unless validName dependency do throwError "invalid functional callee callee"
        if let some requested := requestedHosts.find? (·.functionName == dependency) then
          unless hosted.any (fun (calleeText, _, _, _) => calleeText == dependency) do
            let sourceCallee := dependency.toName
            let some hostOwner := environment.getModuleIdxFor? sourceCallee
              | throwError "functional host has no selected source owner"
            unless environment.header.moduleNames[hostOwner.toNat]? == some moduleText.toName do
              throwError "functional host is outside selected source module: {dependency}"
            let .axiomInfo host ← getConstInfo sourceCallee
              | throwError "functional host requires its original opaque declaration: {dependency}"
            unless host.levelParams.isEmpty do throwError "polymorphic functional host"
            let (parameters, result) ← hostedTypes hostWireRecords staticText host.type
            hosted := hosted ++ [(dependency, requested.externalName, parameters, result)]
        else unless pending.contains dependency do
          pending := pending ++ [dependency]
      index := index+1
    unless hosted.length == requestedHosts.length do throwError "unused functional host declaration"
    return (entries, hosted) : ExportM (List ClosedDeclaration × List HostedSignature)).run ⟨nominals,sourceTarget,borrowedText,vectorAppend,privateOptionalU32,privateVectorLength,privateEnumResult,privateEnumMatch,(privateStrLiterals || staticText),privateOptionalRecord,privateOptionalU32Match,privateVectorIndex,privateNestedOptionalRecord,signedFields,liveIndex,liveUpdate,signedCasts,optionValues,(optionalTextHost || hostedValues),signedStores,optionResults,resultInputs,textResults,realReads,removeName,signedRem,wordBits || wrappingStores,checkedWords,enumResults,scalarResults,scalarEnumMatch,moduleText.toName,inlineRecordCalls,wordPayloads,payloadReads,payloadPairs,payloadRecords,nestedPayloads,taggedResults,closedInstances,genericModule,literalReplace,decimalText,textMaps,formatText,parseText,vecMacro,mutString⟩ |>.run {}).toIO
      {fileName := "closed functional scalar export",fileMap := default} {env := env}
  let records := state.records
  let enums := state.enums
  if closedInstances && state.instances.isEmpty then
    throw (IO.userError "expected a reachable closed instance call")
  let nestedRead := nestedPayloads && payloadReads
  if taggedResults then
    unless wordPayloads && sourceTarget.isSome && state.payloadBases == [0] &&
        enums.isEmpty && hosted.isEmpty && entries.all (fun e => e.loopInfo.isNone &&
        e.parameters.all (fun t => t == .u32 || t == .bool)) do
      throw (IO.userError "expected first-order tagged Results")
    let slots := 1 + records[0]!.fields.size
    unless records.size == slots+1 && records[slots]!.fields.map (·.ty) == #[.u32,.u32] &&
        entries.length ≤ 32 && entries.any (fun e => e.result == .result (.record slots) (.record 0)) &&
        entries.all (fun e =>
          if e.result == .u32 then
            match e.tree with
            | .bind (.result (.record id) (.record 0)) (.call ..)
                (.matchResult (.local 0) _ (.matchOption (.field 0 0 (.local 1)) ..)) => id == slots
            | _ => false
          else !hasOptionMatch e.tree && [.result (.record slots) (.record 0), .result .unit (.record 0),
            .result .u32 (.record 0)].contains e.result) do
      throw (IO.userError "expected tagged errors and a checked two-word record")
  else if nestedRead then
    unless wordPayloads && sourceTarget.isSome && roots.length == 1 && enums.isEmpty && hosted.isEmpty &&
        state.payloadBases.length ≥ 2 && entries.length ≤ 2 &&
        state.payloadBases.foldl (fun n id => n + 1 + records[id]!.fields.size) 0 == records.size &&
        records.all (fun row => (row.fields.filter (fun field => field.ty matches .record _)).size ≤ 1) &&
        entries.zipIdx.all (fun (entry,i) => entry.result == .u32 && entry.loopInfo.isNone &&
          match entry.parameters with
          | [.record id] => (id == 0) == (i == 0) && state.payloadBases.contains id
          | _ => false) do
      throw (IO.userError "expected a nested payload observer")
  else if nestedPayloads then
    unless wordPayloads && sourceTarget.isSome && roots.length == 1 && enums.isEmpty &&
        hosted.isEmpty && nestedConstructors records state.payloadBases entries do
      throw (IO.userError "expected a nested constructor with scalar payload helpers")
  else if payloadReads then
    unless wordPayloads && sourceTarget.isSome && state.payloadType.isSome && hosted.isEmpty &&
        roots.length == 1 && !records.isEmpty && records.size == records[0]!.fields.size + 1 &&
        enums.isEmpty && (if payloadPairs then payloadPair records entries
          else payloadRead records entries payloadMaps) do
      throw (IO.userError "expected a direct payload observation")
  else if payloadRecords then
    unless wordPayloads && sourceTarget.isSome && state.payloadType.isSome && enums.isEmpty &&
        hosted.isEmpty && roots.length == 1 &&
        (payloadRecord records entries || payloadObservation records entries) do
      throw (IO.userError "expected a fresh record with one scalar payload constructor")
  else if wordPayloads then
    unless sourceTarget.isSome && state.payloadType.isSome && enums.isEmpty && hosted.isEmpty &&
        roots.length == 1 && entries.length == 1 && !records.isEmpty &&
        records.size == records[0]!.fields.size + 1 &&
        entries.all (payloadOutput (records.size - 1)) do
      throw (IO.userError "expected closed scalar payload constructors")
  if copyProjections then
    unless enums.isEmpty && records.isEmpty && hosted.isEmpty && entries.length == roots.length &&
        entries.all (fun e => e.choiceEquation.isSome && e.matchers.isEmpty) do
      throw (IO.userError "expected closed scalar projections")
  if enumHelpers then
    -- An enum stays inside the closed call graph. Only the helper may
    -- receive it, and the helper observes the same nominal discriminant.
    let scalarPort := fun ty : Scalar => ty == .u32 || ty == .bool
    let observer := fun entry : ClosedDeclaration => match entry.parameters, entry.result, entry.tree with
      | [.enumeration id], .u32,
        .bind .u32 (.ret (.enumTag actual (.param 0))) (.ret (.cast .u32 (.local 0))) =>
          actual == id
      | _, _, _ => false
    let helpers := entries.drop roots.length
    unless hosted.isEmpty && records.isEmpty && !enums.isEmpty &&
        !helpers.isEmpty && helpers.all observer && entries.all (·.loopInfo.isNone) &&
        (entries.take roots.length).all (fun e => e.parameters.all scalarPort && scalarPort e.result) do
      throw (IO.userError "expected scalar roots with internal enum discriminant helpers")
  if enumResults then
    -- Only u32 observers escape. Internal helpers return a nominal Rust
    -- Result with a unit error or validate an input before returning unit.
    let observes := fun entry : ClosedDeclaration => match entry.result, entry.tree with
      | .u32, .bind (.enumResult id) (.call _ [.param 0])
        (.matchEnumResult actual _ (.local 0) (.matchEnum layout (.local 1) _) _) =>
          id == actual && actual == layout
      | _, _ => false
    let helper := fun entry : ClosedDeclaration => match entry.result with
      | .enumResult _ | .unit => true
      | _ => false
    unless records.isEmpty && !enums.isEmpty && hosted.isEmpty &&
        entries.length > roots.length &&
        entries.all (fun e => e.parameters == [.u32] && e.loopInfo.isNone) &&
        (entries.take roots.length).all observes && (entries.drop roots.length).all helper do
      throw (IO.userError "expected scalar observers of internal enum Results")
  if byteControls then
    unless sourceTarget.isSome && records.isEmpty && enums.isEmpty && hosted.isEmpty &&
        byteControlUnit entries roots.length do
      throw (IO.userError "expected closed byte and word control flow")
  else if fixedDecisions32 then
    unless sourceTarget.any (·.pointerBytes == 4) && entries.length == roots.length &&
        records.isEmpty && enums.isEmpty && hosted.isEmpty && entries.all fixedEntry do
      throw (IO.userError "expected unhosted fixed-width scalar decisions")
  else if sourceTarget.any (·.pointerBytes == 4) then
    unless hosted.isEmpty && enums.isEmpty && entries.all boundedByteSlice &&
        records.all (fun r => r.complete && !r.erased && r.fields.all (fun f => sliceWord f.ty)) do
      throw (IO.userError "expected bounded 32-bit byte-slice functions")
  if frontRemoval then
    let removals := entries.filter (fun e => !scalarOffset e)
    unless entries.length == roots.length && removals.length == 1 &&
        sourceTarget.isSome && hosted.isEmpty && enums.isEmpty &&
        removals.all (fun e => (frontRemovePushes records e).isSome) do
      throw (IO.userError "expected a checked vector front removal")
  if borrowedWrites then
    unless liveUpdate && sourceTarget.isSome && !privateProductResults && vectorAppend &&
        hosted.isEmpty && enums.isEmpty && entries.length == roots.length &&
        entries.any directWordPush && entries.any (directFieldCopy records) &&
        entries.all (fun entry => directWordPush entry || directFieldCopy records entry) do
      throw (IO.userError "expected independent borrowed vector pushes and record field copies")
  else if liveUpdate then
    -- Only the vector roots receive a capacity assumption. A companion
    -- has no vector parameter and must carry the unconditional theorem.
    let updates := entries.filter (fun e => !scalarOffset e)
    unless sourceTarget.isSome && !privateProductResults && vectorAppend &&
        hosted.isEmpty && enums.isEmpty && entries.length == roots.length &&
        !updates.isEmpty && (entries.any scalarOffset == mixedUpdates) &&
        updates.all (fun entry => (liveUpdateCount records entry).isSome) do
      throw (IO.userError (if mixedUpdates then
        "expected live vector updates and independent checked scalar offsets"
        else "expected closed live vector transfers or push chains"))
  if realReads then
    unless liveIndex && records.isEmpty && entries.all (fun f =>
        f.result == .f64 && f.loopInfo.isNone && match f.parameters, f.tree with
        | [.vector .f64], .vectorIndex .f64 (.param 0) (.cast .usize (.literal k)) =>
          k.val < 4294967295
        | [.vector .f64, .u32], .bind .usize (.ret (.cast .usize (.param 1)))
            (.vectorIndex .f64 (.param 0) (.local 0)) => true
        | _, _ => false) do
      throw (IO.userError "expected direct f64 vector reads")
  if recordOptions then
    unless sourceTarget.isSome && !privateProductResults && hosted.isEmpty && enums.isEmpty &&
        !roots.isEmpty && entries.length == roots.length && entries.any (liveRecordOption records) &&
        entries.all (fun e => liveRecordOption records e || scalarOffset e || fieldSumCompanion records e) do
      throw (IO.userError "expected a direct optional field read or fresh conditional record")
  -- Two independent receiver families, one source-target binding. Each
  -- root must satisfy its own complete single-family predicate.
  let resultReads := resultInputs && liveIndex
  let textReads := stringChoices && liveIndex
  if textReads then
    let bit := fun (e : ClosedDeclaration) =>
      e.parameters == [.vector .bool] && liveIndexBody records e
    let view := fun (e : ClosedDeclaration) =>
      e.parameters == [.str] && e.result == .str && e.loopInfo.isNone &&
        ((e.tree matches .text .trim (.param 0)) || (e.tree matches .ret (.param 0)))
    unless sourceTarget.isSome && borrowedText && !privateProductResults && records.isEmpty &&
        hosted.isEmpty && enums.isEmpty && entries.length == roots.length &&
        entries.any bit && entries.any view &&
        entries.all (fun e => bit e || view e) do
      throw (IO.userError "expected independent borrowed text and Boolean vector reads")
  else if resultReads then
    let read := fun (e : ClosedDeclaration) =>
      e.parameters == [.vector .u32, .u32] && liveIndexBody records e
    let observe := fun (e : ClosedDeclaration) =>
      e.parameters == [.result .u32 .bool, .u32] && e.result == .u32 &&
      resultInputBody records e
    unless sourceTarget.isSome && !privateProductResults && records.isEmpty &&
        hosted.isEmpty && enums.isEmpty && entries.length == roots.length &&
        entries.any read && entries.any observe &&
        entries.all (fun e => read e || observe e) do
      throw (IO.userError "expected independent Rust Result matches and indexed word reads")
  else if mixedReads then
    -- Preserve certificate slots while requiring a uniform vector family.
    -- Row and nested reads also require the original borrow witness.
    let reads := entries.filter (fun e => !scalarOffset e)
    unless liveIndex && !realReads && sourceTarget.isSome && !privateProductResults &&
        hosted.isEmpty && enums.isEmpty && entries.length == roots.length &&
        entries.any scalarOffset && !reads.isEmpty &&
        (reads.all (liveIndexBody records) ||
          reads.all (fun e => liveRowRead records e || liveNestedRead e)) do
      throw (IO.userError "expected independent vector reads and checked scalar offsets")
  else if liveIndex then
    unless sourceTarget.isSome && !privateProductResults && hosted.isEmpty &&
        enums.isEmpty && entries.length == roots.length &&
        (realReads || entries.all (liveIndexBody records) ||
          entries.all (fun e => liveRowRead records e || liveNestedRead e)) do
      throw (IO.userError "expected a closed live vector read with a checked u32 selector")
  if ownedLiterals then
    -- Permit only a fresh owned String from a closed Str, and an
    -- optional non-generic single-field record returning that value.
    let refuse := IO.userError "expected a closed promoted String and optional record constructor"
    unless sourceTarget.isSome && borrowedText && !privateProductResults &&
        !roots.isEmpty && (entries.take roots.length).map (·.callee) == roots &&
        enums.isEmpty && hosted.isEmpty && entries.all (fun e =>
          e.parameters.isEmpty && e.loopInfo.isNone) do throw refuse
    let [maker] := entries.filter (fun e => e.result == .string) | throw refuse
    let .text .toOwned (.strLiteral ..) := maker.tree | throw refuse
    if entries.length == 1 then
      unless records.isEmpty do throw refuse
    else
      let [wrap] := entries.filter (fun e => e.result == .record 0) | throw refuse
      let .bind .string (.call target []) (.ret (.record 0 [.local 0])) := wrap.tree | throw refuse
      let [record] := records.toList | throw refuse
      let [field] := record.fields.toList | throw refuse
      unless entries.length == 2 && target == maker.callee && record.complete &&
          !record.product && !record.erased && field.ty == .string do throw refuse
  if promotedChoices then
    -- Only immutable UTF-8 operands can flow through this local. Its sole
    -- consumer is an authenticated private call returning a scalar.
    let refuse := IO.userError "expected a closed promoted text choice and scalar consumer"
    unless sourceTarget.isSome && borrowedText && !privateProductResults &&
        records.isEmpty && enums.isEmpty && hosted.isEmpty && roots.length == 1 do throw refuse
    let [caller, consumer] := entries | throw refuse
    let .bind .str (.branch (.atom (.param 0))
        (.ret (.strLiteral ..)) (.ret (.strLiteral ..)))
        (.call target [.local 0, .literal _]) := caller.tree | throw refuse
    unless caller.parameters == [.bool] && caller.result == .u32 && caller.loopInfo.isNone &&
        target == consumer.callee && consumer.parameters == [.str, .u32] &&
        consumer.result == .u32 && consumer.loopInfo.isNone &&
        (consumer.tree matches .ret (.param 1)) do throw refuse
  if literalReplace then
    let replacement := fun (e : ClosedDeclaration) =>
      e.parameters == [.str] && e.result == .string &&
        (e.tree matches .text (.replace ..) (.param 0))
    unless sourceTarget.isSome && borrowedText && hosted.isEmpty && records.isEmpty &&
        enums.isEmpty && entries.length == roots.length && entries.any replacement &&
        entries.all (fun e => e.loopInfo.isNone && (replacement e || scalarOffset e ||
          (e.parameters == [.string] && e.result == .string && (e.tree matches .ret (.param 0))) ||
          (e.parameters == [.str] && e.result == .bool && (e.tree matches .text .isEmpty (.param 0))) ||
          (e.parameters == [.str] && e.result == .str &&
            ((e.tree matches .ret (.param 0)) || (e.tree matches .text .trim (.param 0)))))) do
      throw (IO.userError "expected a literal str replacement and independent text or offset roots")
  if stringChoices && !textReads then
    -- Public projections copy immutable contents. A direct view may pass
    -- through the pinned trim model. Choices must select an input unchanged.
    let refuse := IO.userError "expected a closed choice between borrowed text parameters"
    unless borrowedText && entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty && entries.any (fun e => e.result == .str) do throw refuse
    for entry in entries do
      -- Every accompanying checked offset needs its own original Rust
      -- declaration. The unbound choice profile remains text-only.
      if sourceTarget.isSome && scalarOffset entry then continue
      unless entry.result == .str && entry.loopInfo.isNone do throw refuse
      let ps := entry.parameters
      if sourceTarget.isSome && ps == [.str] then
        unless (entry.tree matches .ret (.param 0)) || (entry.tree matches .text .trim (.param 0)) do throw refuse
        continue
      let .branch (.atom (.param flag)) (.ret (.param yes)) (.ret (.param no)) := entry.tree
        | throw refuse
      unless ps.length == 3 &&
          ps.count .str == 2 && ps[flag]? == some .bool &&
          ps[yes]? == some .str && ps[no]? == some .str do throw refuse
  if textResults then
    unless sourceTarget.isSome && borrowedText && entries.length == roots.length &&
        hosted.isEmpty && records.isEmpty && enums.isEmpty && entries.all textResultBody do
      throw (IO.userError "expected a conditional borrowed text Rust Result")
  if resultInputs && !resultReads then
    unless sourceTarget.isSome && entries.length == roots.length && hosted.isEmpty &&
        records.all flatResultRecord && enums.isEmpty && entries.any (resultInputBody records) &&
        entries.all (fun e => resultInputBody records e || scalarOffset e) do
      throw (IO.userError "expected a direct scalar Rust Result match")
  if scalarResults then
    let conversions := (entries.take roots.length).any (convertedWordResult entries)
    let layout := if conversions then
        records.size == 1 && records[0]!.complete && !records[0]!.product &&
          !records[0]!.erased && records[0]!.fields.map (·.ty) == #[.u32]
      else records.isEmpty
    unless sourceTarget.isSome == boundScalarResults && hosted.isEmpty && layout && enums.isEmpty &&
        entries.any scalarResultBody &&
        (entries.take roots.length).all (fun e => scalarResultBody e || scalarOffset e ||
          scalarRecovery entries e || scalarTryChain entries e || nestedWordResult entries e ||
          convertedWordResult entries e) &&
        (entries.drop roots.length).all (fun e => scalarResultBody e || wordConversion e) do
      throw (IO.userError "expected a direct or arithmetic scalar Rust Result")
  if optionResults then
    unless sourceTarget.isSome && entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty && entries.all optionResultBody do
      throw (IO.userError "expected a scalar Option match returning a Rust Result")
  if freshRecords then
    unless sourceTarget.isSome && roots.length == 1 && hosted.isEmpty && enums.isEmpty &&
        freshRecordUnit records entries do
      throw (IO.userError "expected a fresh record with one word vector and a private record option")
  if staticText then
    unless sourceTarget.isSome && borrowedText && entries.length == roots.length &&
        records.isEmpty && enums.isEmpty && staticTextUnit entries hosted do
      throw (IO.userError "expected a direct static text producer and sink")
  if hostedValues then
    unless sourceTarget.isSome && vectorAppend && records.isEmpty && enums.isEmpty &&
        hostedValuesUnit entries hosted roots do
      throw (IO.userError "expected scalar calls building a fresh hosted word vector")
  if optionalTextHost then
    let refuse := IO.userError "expected a guarded u32 query returning nested optional text"
    let [(host, _, [.u32], .option .string)] := hosted | throw refuse
    unless sourceTarget.isSome && records.isEmpty && enums.isEmpty &&
        entries.length == roots.length && entries.all (optionalQuery host) do throw refuse
  let textPresence := (optionValues && records.isEmpty && hosted.isEmpty && enums.isEmpty &&
    entries.length == roots.length && entries.all textPresenceTest) ||
    (hostedValues && entries.any textPresenceTest)
  let fieldOptions := optionValues && !records.isEmpty
  if fieldOptions then
    unless entries.length == roots.length && hosted.isEmpty && enums.isEmpty &&
        entries.all (optionFields records) do
      throw (IO.userError "expected a conditional flat record with scalar Option fields")
  else if optionValues && !textPresence then
    unless entries.length == roots.length && hosted.isEmpty &&
        enums.isEmpty && entries.all scalarOptionValue &&
        entries.all (fun entry => some entry.result == (entries.head?).map (·.result)) do
      throw (IO.userError "expected a direct or conditional scalar Option result")
  if methodGroup then
    let publicEntries := entries.take roots.length
    let helpers := entries.drop roots.length
    unless sourceTarget.isSome && publicEntries.map (·.callee) == roots &&
        records.isEmpty && enums.isEmpty && hosted.isEmpty && entries.all (·.loopInfo.isNone) &&
        publicEntries.any wrappedMethod && publicEntries.any (fun e => checkedRoot e helpers) &&
        (publicEntries.filter checkedRemainder).length == 1 && helpers.all checkedHandler &&
        publicEntries.all (fun e => wrappedMethod e || checkedRemainder e || checkedRoot e helpers) do
      throw (IO.userError "expected ordered wrapping and checked methods with one guarded remainder")
  else if signedRem then
    let refuse := IO.userError "expected a direct signed word remainder with two ordered arguments"
    let [entry] := entries | throw refuse
    unless sourceTarget.isSome && roots.length == 1 && hosted.isEmpty && records.isEmpty &&
        enums.isEmpty && entry.parameters == [.i32,.i32] && entry.result == .i32 &&
        entry.loopInfo.isNone do throw refuse
    match entry.tree with
    | .signedRem (.param 0) (.param 1) => pure ()
    | .bind (.option .i32) (.trySignedRem (.param 0) (.param 1))
        (.matchOption (.local 0) (.ret (.signedLiteral ..)) (.ret (.local 1))) => pure ()
    | _ => throw refuse
  if checkedWords && !methodGroup then
    let helpers := entries.drop roots.length
    unless (entries.take roots.length).map (·.callee) == roots &&
        records.isEmpty && enums.isEmpty && hosted.isEmpty &&
        entries.all (fun e => e.loopInfo.isNone) do
      throw (IO.userError "expected ordered checked word declarations")
    if optionInputs then
      -- Require a bound scalar payload. A wildcard or discarded binding
      -- has a different observation schedule at the JavaScript boundary.
      let inputMatch := fun entry : ClosedDeclaration =>
        match entry.parameters, entry.result, entry.tree with
        | [.option .u32], .option .u32,
          .matchOption (.param 0) (.ret (.none .u32))
            (.bind .u32 (.add (.local 0) (.local 0))
              (.ret (.some (.local 1)))) => true
        | [.option .bool], .bool,
          .matchOption (.param 0) (.ret (.boolean _)) (.ret (.local 0)) => true
        | [.option .bool, .option .bool], .bool,
          .matchOption (.param 0)
            (.matchOption (.param 1) (.ret (.boolean _)) (.ret (.local 0)))
            (.ret (.local 0)) => true
        | _, _, _ => checkedHandler entry && (entry.result == .u32 || entry.result == .i32)
      unless sourceTarget.isSome && helpers.isEmpty && entries.any inputMatch &&
          entries.all (fun e => inputMatch e || (e.result == .u32 && checkedReturn e)) do
        throw (IO.userError "expected a checked word Option input and scalar fallback")
    else if entries.any (fun e => match e.result with | .option _ => true | _ => false) then
      unless helpers.isEmpty && entries.all checkedReturn do
        throw (IO.userError "expected direct checked word results")
    else
      unless helpers.all checkedHandler &&
          (entries.take roots.length).all (fun e => checkedRoot e helpers) do
        throw (IO.userError "expected checked word roots with immediate Option consumption")
  if wordBits && !methodGroup then
    let refuse := IO.userError "expected direct bitwise operations on i32 or u32 parameters"
    unless entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty && entries.any (fun e => !scalarOffset e) do throw refuse
    for entry in entries do
      let ty := entry.result
      unless entry.loopInfo.isNone do throw refuse
      if scalarOffset entry || entry.choiceEquation.isSome || wordPipeline entry then continue
      if entry.parameters == [.i32] && signedMatch ty entry.tree then continue
      unless ty == .u32 || ty == .i32 do throw refuse
      match entry.tree with
      | .bind .unit (.branch (.atom (.not (.equal (.param 0) (.signedLiteral ..))))
          (.ret .unit) .assertFail) (.ret (.param 0)) =>
        unless ty == .i32 && entry.parameters == [.i32] do throw refuse
      | .negate (.param 0) =>
        unless ty == .i32 && entry.parameters == [.i32] do throw refuse
      | .bind .i32 (.negate (.param 0)) (.shift _ (.local 0) (.param 1)) =>
        unless ty == .i32 && (entry.parameters == [.i32, .u32] ||
          entry.parameters == [.i32, .i32]) do throw refuse
      | .shift _ (.param 0) (.param 1) =>
        unless entry.parameters == [ty, .u32] || entry.parameters == [ty, .i32] do throw refuse
      | .ret (.wrap .sub (.literal n) (.param 0)) =>
        unless n.val == 0 && ty == .u32 && entry.parameters == [.u32] do throw refuse
      | .ret (.wrap .sub (.signedLiteral n _) (.param 0)) =>
        unless n == 0 && ty == .i32 && entry.parameters == [.i32] do throw refuse
      | .ret (.wrap op (.param 0) (.param 1)) =>
        unless entry.parameters == [ty, op.rightType ty] do throw refuse
      | .ret (.word _ (.param 0) (.param 1)) =>
        unless entry.parameters == [ty, ty] do throw refuse
      | .ret (.complement (.param 0)) =>
        unless entry.parameters == [ty] do throw refuse
      | _ => throw refuse
  if vecMacro then
    let refuse := IO.userError "expected vec! of parameters returned"
    unless entries.length == roots.length && hosted.isEmpty && records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      unless entry.loopInfo.isNone && entry.result == .vector .u32 && entry.parameters.all (· == .u32) do throw refuse
      match entry.tree with
      | .vectorList .u32 values =>
        unless values.all (fun v => match v with | .param _ => true | _ => false) do throw refuse
      | .vectorRepeat .u32 (.param _) (.param _) => pure ()
      | _ => throw refuse
  if parseText then
    let refuse := IO.userError "expected parse().unwrap_or(fallback) of two parameters"
    unless entries.length == roots.length && hosted.isEmpty && records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      match entry.tree with
      | .parseOr sg (.param 0) (.param 1) =>
        unless entry.loopInfo.isNone && entry.result == (if sg then .i32 else .u32) do throw refuse
      | _ => throw refuse
  if formatText then
    let refuse := IO.userError "expected format! of parameters with plain {} placeholders"
    unless entries.length == roots.length && hosted.isEmpty && records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      unless entry.loopInfo.isNone && entry.result == .string && formatShape entry.tree do throw refuse
  if decimalText then
    let refuse := IO.userError "expected to_string of a single u32 or i32 parameter"
    unless entries.length == roots.length && hosted.isEmpty && records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      unless entry.loopInfo.isNone do throw refuse
      match entry.parameters, entry.result, entry.tree with
      | [.i32], .string, .text (.decimal true) (.param 0)
      | [.u32], .string, .text (.decimal false) (.param 0) => pure ()
      | _, _, _ => throw refuse
  if signedCasts then
    let refuse := IO.userError "expected a direct cast between i32 and u32"
    unless entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      unless entry.loopInfo.isNone do throw refuse
      match entry.parameters, entry.result, entry.tree with
      | [.i32], .u32, .ret (.cast .u32 (.param 0))
      | [.u32], .i32, .ret (.cast .i32 (.param 0)) => pure ()
      | _, _, _ => throw refuse
  if wrappingStores then
    unless sourceTarget.isSome && !privateProductResults && entries.length == roots.length &&
        hosted.isEmpty && enums.isEmpty && entries.any (wrappingStore records) &&
        entries.all (fun e => wrappingStore records e || scalarOffset e) do
      throw (IO.userError "expected a wrapping word field increment with optional scalar offsets")
  if livePair then
    let updates := entries.filter (fun e => !scalarOffset e)
    unless sourceTarget.isSome && !privateProductResults && entries.length == roots.length &&
        updates.length == 1 && hosted.isEmpty && enums.isEmpty && updates.all (pairUpdate records) do
      throw (IO.userError "expected one checked pair of updated record states or a word and updated state")
  if textStores then
    let refuse := IO.userError "expected a borrowed string copied into one owned field"
    unless sourceTarget.isSome && borrowedText && entries.length == roots.length &&
        hosted.isEmpty && enums.isEmpty && !privateProductResults do throw refuse
    for entry in entries do
      let [.record id, .str] := entry.parameters | throw refuse
      let some layout := records[id]? | throw refuse
      let [field] := layout.fields.toList | throw refuse
      let .bind .string (.text .toOwned (.param 1)) (.ret (.record parent [.local 0])) :=
        entry.tree | throw refuse
      unless entry.result == .record id && parent == id && field.ty == .string &&
          layout.complete && !layout.erased && !layout.product && entry.loopInfo.isNone do
        throw refuse
  if signedStores then
    -- A functional replacement checks the value only. A mutable caller
    -- must independently establish the original place and store schedule.
    let refuse := IO.userError "expected a direct replacement of one signed i32 field"
    unless sourceTarget.isSome && entries.length == roots.length && hosted.isEmpty &&
        enums.isEmpty && !privateProductResults do throw refuse
    for entry in entries do
      let [.record id, .i32] := entry.parameters | throw refuse
      let some layout := records[id]? | throw refuse
      let [field] := layout.fields.toList | throw refuse
      let .ret (.record parent [.param 1]) := entry.tree | throw refuse
      unless entry.result == .record id && parent == id && field.ty == .i32 &&
          layout.complete && !layout.erased && !layout.product && entry.loopInfo.isNone do
        throw refuse
  if signedFields then
    let refuse := IO.userError "expected a direct signed field on a flat record"
    unless entries.length == roots.length && hosted.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      let [.record id] := entry.parameters | throw refuse
      let .ret (.field parent index (.param 0)) := entry.tree | throw refuse
      let some layout := records[id]? | throw refuse
      let some field := layout.fields[index]? | throw refuse
      unless parent == id && entry.result == .i32 && field.ty == .i32 &&
          layout.complete && !layout.erased && !layout.product &&
          layout.fields.all (fun f => [.i32, .u32, .bool].contains f.ty) do throw refuse
  let isOptionalRecord : Scalar → Bool
    | .optionalRecord _ => true
    | _ => false
  for entry in entries.take roots.length do
    if !privateProductResults && !recordOptions && (isOptionalRecord entry.result || entry.parameters.any isOptionalRecord) then
      throw (IO.userError "public Aeneas optional records are outside current admission")
    if (!privateProductResults && !livePair && !textMaps && hasProduct records entry.result) ||
        entry.parameters.any (hasProduct records) then
      throw (IO.userError "public product signatures are outside current admission")
  for entry in entries.take roots.length do
    if entry.parameters.contains .usize || entry.result == .usize || entry.result == .bytes then
      throw (IO.userError "public Aeneas usize/slice results are outside current admission")
  for entry in entries.take roots.length do
    if !stringChoices && !literalReplace && entry.result == .str then
      throw (IO.userError "public borrowed string results are outside current admission")
  for record in records do
    if record.fields.any (fun field => match field.ty with | .optionalRecord _ => true | _ => false) then
      throw (IO.userError "functional optional record fields require separate lowering")
    if record.fields.any (fun field => field.ty == .str) then
      throw (IO.userError "functional borrowed string fields are outside current admission")
    if record.fields.any (fun field => field.ty == .usize || field.ty == .bytes) then
      throw (IO.userError "pointer-aware Aeneas aggregate fields are outside current admission")
  -- Only the explicitly checked output constructors above can expose a
  -- scalar Option field. Each input mode checks a single direct match.
  for entry in entries do
    if !(liveIndex || optionResults || textPresence || checkedWords) && entry.parameters.any isOption then
      throw (IO.userError "Aeneas option parameters are outside current admission")
    if entry.loopInfo.isSome && (isOption entry.result || hasOptionMatch entry.tree ||
        ((encode entry.tree).splitOn "{\"option\":").length > 1) then
      throw (IO.userError "Aeneas options in loops are outside current admission")
  for record in records do
    if !fieldOptions && !wordPayloads && !textMaps && record.fields.any (fun field => isOption field.ty) then
      throw (IO.userError "Aeneas option record fields are outside current admission")
  -- Results likewise: results, constructors and matches in loop-free bodies.
  for entry in entries do
    if !resultInputs && entry.parameters.any isResult then
      throw (IO.userError "Aeneas result parameters are outside current admission")
    if entry.loopInfo.isSome && (isResult entry.result || hasResultMatch entry.tree ||
        ((encode entry.tree).splitOn "{\"result\":").length > 1) then
      throw (IO.userError "Aeneas results in loops are outside current admission")
  for record in records do
    if record.fields.any (fun field => isResult field.ty) then
      throw (IO.userError "Aeneas result record fields are outside current admission")
  for record in records do
    unless validName record.declName.toString do throw (IO.userError "unsupported functional record name")
    if record.product then continue
    let some owner := env.getModuleIdxFor? record.declName | throw (IO.userError "record has no source owner")
    unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
      throw (IO.userError "record is outside selected source module")
  -- Payload enums in loops would need their own decoder.
  let payloadIds := (List.range records.size).filter (fun id => !records[id]!.variants.isEmpty)
  let rec holdsPayload (fuel : Nat) (ty : Scalar) : Bool := match fuel, ty with
    | 0, _ => true
    | fuel+1, .record id => !records[id]!.variants.isEmpty || records[id]!.fields.any (fun f => holdsPayload fuel f.ty)
    | fuel+1, .vector element => match element with | .record id => holdsPayload fuel (.record id) | _ => false
    | fuel+1, .optionalRecord id => holdsPayload fuel (.record id)
    | fuel+1, .option payload => holdsPayload fuel payload
    | fuel+1, .result ok err => holdsPayload fuel ok || holdsPayload fuel err
    | _, _ => false
  unless payloadIds.isEmpty do
    -- A root may take or return a payload enum itself: the emitter shows it as
    -- the default emitter's `{ $tag, … }` object. Records holding one are not
    -- admitted at the boundary yet.
    let directPayload : Scalar → Bool
      | .record id => !records[id]!.variants.isEmpty
      | _ => false
    for entry in entries.take roots.length do
      if entry.parameters.any (fun ty => !directPayload ty && holdsPayload 257 ty) ||
          (!directPayload entry.result && holdsPayload 257 entry.result) then
        throw (IO.userError "payload enums at the export boundary are outside current admission")
    for entry in entries do
      if entry.loopInfo.isSome then
        throw (IO.userError "payload enums in loop units are outside current admission")
      for ty in entry.parameters do
        if holdsPayload 257 ty && !(ty matches .record _) then
          throw (IO.userError "payload enums inside vectors, options or results are outside current admission")
        if let .record id := ty then
          if records[id]!.variants.isEmpty && holdsPayload 257 ty then
            throw (IO.userError "records holding payload enums as parameters are outside current admission")
    for record in records do
      if record.fields.any (fun f => !(f.ty matches .record _) && holdsPayload 257 f.ty) then
        throw (IO.userError "payload enums inside vectors, options or results are outside current admission")
    unless state.optionalRecords.isEmpty do
      throw (IO.userError "payload enums with optional records are outside current admission")
  let payloadCases := (List.range records.size).filter (fun id => !records[id]!.product && holdsPayload 257 (.record id))
    |>.map (fun id => "_root_." ++ records[id]!.declName.toString)
  for info in enums do
    unless validName info.declName.toString && validName info.observer.toString &&
        info.constructors.all (fun row => validName row.1.toString) do
      throw (IO.userError "unsupported functional enum name")
    let observedNames := #[info.declName, info.observer] ++ info.constructors.map Prod.fst
    for observedName in observedNames do
      let some owner := env.getModuleIdxFor? observedName | throw (IO.userError "enum observation has no source owner")
      unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throw (IO.userError "enum observation is outside selected source module")
  let plans ← entries.zipIdx.mapM fun (entry, position) => entry.parameters.zipIdx |>.mapM fun (ty,index) => do
    if nestedRead then
      let .record base := ty | throw (IO.userError "expected a nested enum parameter")
      return ({pattern := "raw", source := "p0", patternIsBinding := true,
               checks := [⟨"p0","raw",s!"decodePayload{base}"⟩]} : ParameterPlan)
    if payloadReads || (payloadRecords && ty == .record 0) then
      let raw := if payloadPairs then s!"raw{index}" else "raw"
      return ({pattern := raw, source := s!"p{index}", patternIsBinding := true,
               checks := [⟨s!"p{index}",raw,"decodePayload"⟩]} : ParameterPlan)
    let allowEnum := privateEnums || (enumHelpers && position >= roots.length)
    parameterPlan records ty s!"p{index}" privateVectors allowEnum (optionalRecords := hostWireRecords || recordOptions)
      (liveIndex := liveIndex) (optionResults := optionResults) (resultInputs := resultInputs)
      (textPresence := textPresence) (checkedWords := checkedWords) (optionInputs := optionInputs)
  let hostPlans ← hosted.mapM fun (_, _, parameters, _) =>
    parameters.zipIdx |>.mapM fun (ty, index) => parameterPlan records ty s!"h{index}" true false
  let loopPlans ← entries.mapM fun entry => entry.loopInfo.mapM fun info =>
    parameterPlan records info.result "result" privateVectors privateEnums (optionalRecords := hostWireRecords)
  let decoderPlans := plans.flatten ++ loopPlans.filterMap id
  let decodedVectors := ((decoderPlans ++ hostPlans.flatten).flatMap
    (fun plan => plan.vectorCodecs ++ plan.optionalVectors)).eraseDups
  let decodedEnums := (decoderPlans.flatMap (·.enumCodecs)).eraseDups
  let decodedOptions := (decoderPlans.flatMap (·.optionalRecordCodecs)).eraseDups
  let expandedVectorProofs := privateNestedOptionalRecord || (vectorAppend && (privateVectorLength || privateVectorIndex))
  let privateRoundtrip :=
    decodedVectors.map (fun element => vectorDecoderName element ++ "_roundtrip") ++
    decodedEnums.flatMap (fun id => (enumDecoderName id ++ "_roundtrip") ::
      (List.range enums[id]!.constructors.size).map (enumLiteralDecoderName id)) ++
    decodedOptions.map (fun id => optionalRecordDecoderName id ++ "_roundtrip")
  let codecs := enumCodecDefinitions enums scalarEnumMatch ++
    (if privateEnumResult then enumResultCodecDefinitions enums else "") ++
    (if privateEnumMatch then enumMatchDefinitions enums else "") ++ (← if nestedPayloads then
      pure (String.join (state.payloadBases.reverse.map fun id =>
        payloadCodec records id ++ if nestedRead then nestedDecoder records id else ""))
    else if payloadRecords || taggedResults then do
      let count := records.size - 1
      let product ← codecDefinitions records (List.range count)
      let sum := records.extract 0 count
      pure (payloadCodec sum ++ product ++ if payloadRecords && entries.length == 4 then payloadDecoder sum else "")
    else if wordPayloads then pure (payloadCodec records ++ if payloadReads then payloadDecoder records else "")
    else codecDefinitions records (signedCopy := state.signedProduct)) ++
    (← optionalRecordCodecDefinitions records state.optionalRecords privateNestedOptionalRecord) ++
    (← optionalRecordDecoderDefinitions records decodedOptions) ++
    (← if resultInputs then resultPayloadDecoders records else pure "") ++
    (← privateVectorDefinitions records decodedVectors expandedVectorProofs (!hosted.isEmpty)
      (decoderPlans.flatMap (·.optionalVectors))) ++ privateEnumDefinitions enums decodedEnums
  let mappedVectorRules := if expandedVectorProofs then
      "AeneasScalar.evalVectorLength_mapped" ::
        decodedVectors.map (fun element => vectorDecoderName element ++ "_roundtrip_mapped")
    else []
  let codecIds := if nestedPayloads then state.payloadBases else if payloadRecords || taggedResults then [0, records.size - 1] else List.range (if wordPayloads then 1 else records.size)
  let codecNames := codecIds.map (fun id => s!"encodeRecord{id}") ++ (enums.toList.zipIdx.flatMap (fun (info,id) => (List.range info.constructors.size).map (fun index => s!"enum_observe{id}_{index}")))
  let layouts := layoutTerms records
  let mut programs := ""
  let loops := entries.any (fun entry => hasLoop entry.tree)
  let callDefinition := if loops || !hosted.isEmpty then "noncomputable def" else "def"
  let callNames := hosted.map (fun (calleeName, _, _, _) => calleeName) ++ entries.map (·.callee)
  let mut decoders := ""
  let mut proofs := ""
  for (((calleeText, _, _, result), hostPlan), index) in (hosted.zip hostPlans).zipIdx do
    decoders := decoders ++ callDecoder callDefinition index calleeText hostPlan result
  let mut documents := []
  let mut byteProofs := ""
  let mut encodingState : EncodingState := {}
  let mut byteLemmas : List String := []
  for (((entry,parameters),loopPlan),i) in ((entries.zip plans).zip loopPlans).zipIdx do
    -- Keep ordinary methods, optional consumers and guarded remainders
    -- on their original proof paths, including the actual declaration ID.
    let signedRem := signedRem && (!methodGroup || checkedRemainder entry)
    let checkedWords := checkedWords && !(methodGroup && (signedRem || wrappedMethod entry))
    let program := s!"program{i}"
    programs := programs ++ s!"def {program} : Tree := {term entry.tree}\n"
    let names := entry.parameters.zipIdx |>.map (fun (_,j) => s!"p{j}")
    let binders := entry.parameters.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
    let values := entry.parameters.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
    let slot := state.instances.find? (·.key == entry.callee)
    let target := slot.map ClosedInstance.source
    let source := target.getD ("_root_." ++ entry.callee) ++ " " ++ String.intercalate " " names
    let index := hosted.length + i
    decoders := decoders ++ callDecoder callDefinition index entry.callee parameters entry.result target
    let readCases := match entry.parameters with
      | [.record id] => if nestedRead then nestedCases records id else ""
      | _ => ""
    let wordPayloadCases := if payloadPairs then "cases p0 <;> cases p1" else "cases p0"
    let projection ← if payloadRecords && entries.length == 4 && i == 0 then do
        let some sum := records.back?.bind (fun r => r.fields.find? (·.ty == .record 0))
          | throw (IO.userError "missing record sum field")
        pure sum.projection.toString
      else pure ""
    let payloadParam := payloadReads || (payloadRecords && entry.parameters == [.record 0])
    let calleeFinish := if nestedRead then
        readCases ++ s!"exact (calls_lookup{index} _).trans (by rfl)\n"
      else if payloadParam then
        s!"{wordPayloadCases} <;> exact (calls_lookup{index} _).trans (by rfl)\n"
      else if parameters.all (·.checks.isEmpty) then
        s!"exact (calls_lookup{index} _).trans (by rfl)\n"
      else
        "simp only [" ++ String.intercalate "," ([s!"calls_lookup{index}", s!"callDecoder{index}"] ++
          aggregateRoundtripRules parameters) ++ "]\n"
    let callRules ← (callees entry.tree).eraseDups.mapM fun calleeName => do
      let some index := callNames.findIdx? (· == calleeName)
        | throw (IO.userError "missing checked resolver declaration")
      pure [s!"calls_lookup{index}", s!"callDecoder{index}"]
    let observationRules := (List.range enums.size).flatMap (fun id =>
      [s!"enum_tag{id}"] ++ (if scalarEnumMatch then [s!"enum_tag_literal{id}"] else []) ++ [s!"readEnum{id}"])
    let textCalls := (entry.textCalls ++ (entry.loopInfo.map (·.textCalls)).getD []).eraseDups
    let ordered := textCalls.any ordNames.contains
    let textCalls := if textCalls.contains ``Aeneas.Std.core.cmp.impls.OrdU32.clamp
      then textCalls ++ [``Aeneas.Std.UScalar.clamp] else textCalls
    let textAliases := textCalls.filterMap fun aliasDecl =>
      if aliasDecl.getPrefix.toString == "AeneasBorrowedText" then none else some ("_root_." ++ aliasDecl.toString)
    let negationSimps := entry.negationRules.map (fun n => "_root_." ++ n.toString)
    let inlinedRules := state.inlined.map fun inlinedDecl => "_root_." ++ inlinedDecl.toString
    let simps := negationSimps ++ [program] ++ callRules.flatten ++ inlinedRules ++
      (if state.reassociated then ["Aeneas.Std.bind_assoc"] else []) ++
      (if state.substitutedOk then ["Aeneas.Std.bind_ok"] else []) ++ ["evalCalls","evalArguments","evalExpr","equalValues","evalCondition","castValue","narrowLongValue",
      "AeneasScalar.WordOp.apply","evalWrapping","evalShift","AeneasScalar.ShiftOp.apply","AeneasScalar.LongCmp.apply","AeneasScalar.LongOp.apply",
      "Aeneas.Std.lift","massert","bne","Bool.beq_eq_decide_eq","pure_tc_eq","bind_tc_eq","UScalar.eq_equiv_bv_eq","AeneasScalar.u32_cases","AeneasScalar.u8_cases","AeneasScalar.unit_eta"] ++
      (if wordBits && signedMatch entry.result entry.tree then ["IScalar.eq_equiv_bv_eq", "AeneasScalar.i32_cases"] else []) ++
      (match entry.tree with
       | .negate .. => ["evalNegate"]
       | .arithmetic .. => ["evalArithmetic"]
       | .bind .. => if wordBits && !wrappingStores then ["evalArithmetic", "evalNegate"] else []
       | _ => []) ++
      codecNames ++ observationRules ++
      (if state.usesByteEmpty then ["AeneasPredicate.byte_slice_empty"] else []) ++
      (if textCalls.isEmpty then [] else "evalText" :: textAliases) ++
      privateRoundtrip ++ mappedVectorRules ++
      (if hosted.isEmpty then [] else decodedVectors.map (fun element => vectorDecoderName element ++ "_empty")) ++
      (if state.usesWordArray then
        ["AeneasScalar.wordArrayGet_make", "evalArrayIndex", "List.map_cons", "List.map_nil",
         "Aeneas.Std.bind_assoc", "Aeneas.Std.bind_ok"] else []) ++
      (if liveIndex || state.usesLiteralIndex then ["AeneasPrivateDecoders.castLiteralIndex"] else []) ++
      (if privateVectorIndex then
        ["AeneasScalar.evalVectorIndex_encodeVector", "AeneasScalar.evalVectorIndex_mapped", "Aeneas.Std.bind_assoc"]
      else []) ++
      (if privateEnumResult then
        ["Aeneas.Std.bind_assoc", "Aeneas.Std.bind_ok", "AeneasScalar.bind_enumResult_cases"] ++
        (List.range enums.size).flatMap (fun id =>
          [s!"enum_result_match{id}", s!"encodeEnumOk{id}", s!"encodeEnumErr{id}"])
      else []) ++
      (if privateEnumMatch then
        ["evalEnumArmsCalls", "Aeneas.Std.bind_ok"] ++ (List.range enums.size).flatMap
          (fun id => [s!"enum_match{id}", s!"bind_enum_match{id}"])
      else []) ++
      (if privateOptionalU32Match || !state.optionalRecords.isEmpty then
        ["Aeneas.Std.bind_assoc", "Aeneas.Std.bind_ok", "AeneasScalar.bind_option_record_cases"]
      else []) ++
      (if privateOptionalU32Match then ["AeneasScalar.evalOptionalU32_encoded"] else []) ++
      (if state.optionalRecords.isEmpty then [] else
        optionalRecordSimp ++
          (if privateNestedOptionalRecord then nestedOptionalRecordSimp [] else []) ++
          state.optionalRecords.flatMap (fun id =>
          [s!"optional_record_none{id}", s!"optional_record_some{id}", s!"optional_record_match{id}"])) ++
      (match removeName with
       | some removeDecl => ["_root_." ++ removeDecl.toString]
       | none => []) ++
      (if vectorAppend then ["evalVectorAppend","encodeVector","AeneasVectorAppend.push_bounded",
        "Aeneas.Std.alloc.vec.Vec.from_val","List.map_append","List.map_cons","List.map_nil",
        "List.length_append","List.length_nil","List.length_cons","List.nil_append","U32.max_eq",
        "Nat.reduceLT","Nat.reduceAdd","Nat.zero_add","ne_self_iff_false","ite_false","ite_true"] else []) ++
      (if records.any (·.product) then ["Aeneas.Std.uncurry"] else []) ++ ["List.mapM", "List.mapM.loop"] ++
      (if textMaps then ["AeneasScalar.evalMapContains", "AeneasScalar.evalMapLen", "AeneasScalar.evalMapInsert", "AeneasTextMap.new", "Aeneas.Std.bind_ok",
        "AeneasScalar.encodeOption"] else []) ++
      (if fieldOptions || entries.any (fun e => isOption e.result || hasOptionMatch e.tree) then ["AeneasScalar.encodeOption"] else []) ++
      (if optionResults || resultInputs || textResults ||
          entries.any (fun e => isResult e.result || hasResultMatch e.tree) then
        ["AeneasScalar.encodeResult", "Aeneas.Std.core.result.Result.unwrap",
         "Aeneas.Std.core.result.Result.expect", "Aeneas.Std.core.result.Result.unwrap_or",
         "Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch",
         "Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual",
         "Aeneas.Std.core.convert.FromSame", "Aeneas.Std.core.convert.FromSame.from"] else []) ++
      (if payloadIds.isEmpty then [] else
        ["AeneasScalar.u32_literal_bv_eq", "AeneasScalar.sameValue", "AeneasScalar.sameValues"] ++
          payloadIds.flatMap (fun id => [s!"decodePayload{id}", s!"decodePayloadLax{id}"]))
    proofs := proofs ++ "theorem callee_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
      " : calls " ++ reprStr entry.callee ++ " [" ++ String.intercalate "," values ++
      "] = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++ calleeProof records (entry.parameters.zip names) (finish := calleeFinish) ++
      "#print axioms callee_eq" ++ toString i ++ "\n"
    if let (some loopInfo, some plan) := (entry.loopInfo, loopPlan) then
      proofs := proofs ++ (← loopProofText records i entry.parameters program source entry.equation.toString loopInfo plan simps)
    else
      -- Use metadata-based delta expansion, avoiding unstable auxiliary names
      -- in generated simp syntax. Every resulting proof is kernel checked.
      let unfold := if entry.matchers.isEmpty then
          let equations := entry.equation :: entry.choiceEquation.toList
          let names := equations.map fun eqn => "_root_." ++ eqn.toString
          "  conv_rhs => rw [" ++ String.intercalate ", " names ++ "]\n"
        else "  scalar_expand_matchers _root_." ++ (slot.map (·.functionName.toString)).getD entry.callee ++ "\n"
      let (domain, facts, room) ← if frontRemoval && !scalarOffset entry then do
          let some n := frontRemovePushes records entry | throw (IO.userError "missing front removal")
          pure (liveUpdateProof n)
        else if borrowedWrites then
          -- The field-copy equation has no capacity hypothesis.
          if directWordPush entry then pure (liveUpdateProof 1) else pure ("","",[])
        else if liveUpdate && !scalarOffset entry then do
          let some count := liveUpdateCount records entry | throw (IO.userError "missing push schedule")
          pure (liveUpdateProof count)
        else pure ("","",[])
      proofs := proofs ++ "theorem source_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++ domain ++
        " :\n  evalCalls calls [" ++ String.intercalate "," values ++ "] [] " ++ program ++
        " = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++
        unfold ++ facts ++
        (if frontRemoval && !scalarOffset entry then
          -- The pure element and remainder theorem is independent of the live Rust ABI.
          let lemmas := String.intercalate "," (room ++ simps)
          match entry.tree with
          | .bind (.record 0) (.vectorRemoveFront .u32 0 (.param 0)) (.ret (.field 0 0 (.local 0))) =>
            -- Unfold the two evaluators' definitionally equal field matches.
            "  simpa [evalWith," ++ lemmas ++ "] using! AeneasFrontRemoval.ownedFront .u32 0 Value.uint p0\n"
          | _ =>
            let frontLaw := match entry.tree with
              | .vectorRemoveFront .u32 0 (.param 0) => "AeneasFrontRemoval.front .u32 0 Value.uint p0"
              | .vectorRemoveFront (.record 0) 1 (.param 0) => "AeneasFrontRemoval.front (.record 0) 1 encodeRecord0 p0"
              | _ => "AeneasFrontRemoval.pushFront p0 p1 0 (by simpa only [U32.max_eq] using room0)"
            "  simpa [" ++ lemmas ++ "] using " ++ frontLaw ++ "\n"
        else if taggedResults && entry.result == .u32 then
          -- The checked observer binds a Result before inspecting its error.
          -- Case splitting on the tag first would lose the successful record.
          let lemmas := String.intercalate "," simps
          "  simp [" ++ String.intercalate "," ([program] ++ callRules.flatten) ++
          ",evalCalls,evalArguments,evalExpr,AeneasScalar.encodeResult," ++
          "Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok,pure_tc_eq,bind_tc_eq]\n" ++
          "  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)\n" ++
          "  cases v with\n  | Ok _ => scalar_finish [" ++ lemmas ++ "]\n" ++
          "  | Err f => cases f <;> scalar_finish [" ++ lemmas ++ "]\n"
        else if scalarResults && scalarTryChain entries entry then
          "  simp [" ++ String.intercalate "," ([program] ++ callRules.flatten) ++
          ",evalCalls,evalArguments,evalExpr,pure_tc_eq,bind_tc_eq,AeneasScalar.encodeResult," ++
          "Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok]\n" ++
          s!"  iterate {(callees entry.tree).length}\n" ++
          "    refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)\n" ++
          "    cases v using Aeneas.Std.core.result.Result.casesOn <;> simp only [" ++
          "Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch," ++
          "Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual," ++
          "Aeneas.Std.bind_ok," ++
          "Aeneas.Std.bind_assoc,bind_tc_eq]\n" ++
          "    case Err => rfl\n"
        else if scalarResults && (scalarRecovery entries entry || nestedWordResult entries entry ||
            convertedWordResult entries entry) then
          "  simp [" ++ String.intercalate "," ([program] ++ callRules.flatten) ++
          ",evalCalls,evalArguments,evalExpr," ++
          (if convertedWordResult entries entry then "pure_tc_eq,bind_tc_eq,"
           else "equalValues,evalCondition,Bool.beq_eq_decide_eq,pure_tc_eq,bind_tc_eq,UScalar.eq_equiv_bv_eq,") ++
          "AeneasScalar.encodeResult," ++
          "Aeneas.Std.bind_assoc,Aeneas.Std.bind_ok]\n" ++
          "  refine congrArg (Aeneas.Std.bind _) (funext fun v => ?_)\n" ++
          "  cases v <;> scalar_finish [" ++ String.intercalate "," (simps ++
            if nestedWordResult entries entry || convertedWordResult entries entry then
              ["Aeneas.Std.core.result.Result.Insts.CoreOpsTry.branch",
               "Aeneas.Std.core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual"]
            else []) ++ "]\n"
        else if payloadRecords && entries.length == 4 && i == 0 then
          let prepare := [program] ++ callRules.flatten ++
            ["evalCalls","evalArguments","evalExpr","pure_tc_eq","bind_tc_eq"] ++ codecNames ++
            ["decodePayload","Aeneas.Std.bind_assoc","Aeneas.Std.bind_ok"]
          let lemmas := String.intercalate "," (simps ++ ["decodePayload","Aeneas.Std.bind_assoc","Aeneas.Std.bind_ok"])
          "  simp [" ++ String.intercalate "," prepare ++ "]\n" ++
          "  refine congrArg (Aeneas.Std.bind _) (funext fun row => ?_)\n" ++
          "  cases h : _root_." ++ projection ++ " row <;> scalar_finish [h," ++ lemmas ++ "]\n"
        else if nestedRead then
          let rules := state.payloadBases.map fun id => s!"decodePayload{id}"
          "  " ++ readCases ++ "scalar_finish [" ++ String.intercalate "," (simps ++ rules) ++ "]\n"
        else if payloadParam then
          "  " ++ wordPayloadCases ++ " <;> scalar_finish [" ++ String.intercalate "," (simps ++ ["decodePayload"]) ++ "]\n"
        else if checkedWords then checkedProof entry simps
        else if (resultInputs && entry.parameters.any isResult) ||
            (recordOptions && entry.parameters.any isOptionalRecord) ||
            ((textPresence || liveIndex || optionResults) && entry.parameters.any isOption) then
          "  cases p0 <;> scalar_finish [" ++ String.intercalate "," simps ++ "]\n"
        else if signedRem && hasOptionMatch entry.tree then
          "  cases hr : I32.checked_rem p0 p1 <;> scalar_finish [hr,evalTryRem," ++ String.intercalate "," simps ++ "]\n"
        else sourceProofTactic entry.tree program (room ++ simps) payloadCases ordered) ++
        "#print axioms source_eq" ++ toString i ++ "\n"
      -- A callee that takes a payload or private fieldless enum decodes it
      -- exactly, so every argument list either fails or runs the program (the
      -- checker's FnsOk).
      let payloadParam := fun (plan : ParameterPlan) => plan.checks.any fun check =>
        check.decoder.startsWith "decodePayload" || (scalarEnumMatch && check.decoder.startsWith "decodePrivateEnum")
      if parameters.any payloadParam && parameters.all (fun plan => payloadParam plan || plan.checks.isEmpty) &&
          entry.parameters.all (fun ty => match ty with | .record id => !records[id]!.variants.isEmpty | _ => true) then
        let binderNames := parameters.zipIdx.map fun (plan, j) => if payloadParam plan then s!"p{j}raw" else s!"p{j}"
        let decodes := parameters.zipIdx.filterMap fun (plan, j) =>
          plan.checks.head?.map fun check =>
            s!"    cases h{j} : {check.decoder} p{j}raw with\n    | none => exact .inl (by simp_all)\n    | some p{j} =>\n" ++
            s!"    have e{j} := {check.decoder}_sound _ _ h{j}; subst e{j}\n"
        let hyps := parameters.zipIdx.filterMap fun (plan, j) => if payloadParam plan then some s!"h{j}" else none
        proofs := proofs ++ s!"theorem call_ok{index} (vs : List Value) :\n  calls {reprStr entry.callee} vs = .fail .undef ∨\n" ++
          s!"    calls {reprStr entry.callee} vs = evalCalls calls vs [] {program} := by\n" ++
          s!"  rw [calls_lookup{index}]; unfold callDecoder{index}; split\n  next _ _ " ++ String.intercalate " " binderNames ++ " _ =>\n" ++
          String.join decodes ++
          s!"    exact .inr (by simpa [" ++ String.intercalate ", " hyps ++ s!"] using (source_eq{i} " ++ String.intercalate " " names ++ ").symm)\n" ++
          "  next => exact .inl rfl\n" ++ s!"#print axioms call_ok{index}\n"
    if signedRem then
      if let .bind _ _ (.matchOption _ (.ret (.signedLiteral n _)) _) := entry.tree then
        let fallback := s!"(I32.ofIntCore ({n}) (by decide))"
        proofs := proofs ++
          s!"theorem checked_eq{i} (p0 p1 : I32) : remOr " ++ fallback ++ " (guardSignedRem p0 p1 " ++
          s!"(evalCalls calls [Value.signed p0,Value.signed p1] [] {program})) = remOr " ++ fallback ++
          " (checkedSignedRem p0 p1) := by\n" ++
          "  cases hr : I32.checked_rem p0 p1 <;>\n" ++
          s!"    simpa [{program},evalCalls,evalExpr,evalTryRem,hr,bind_tc_eq] using guardTryRem_spec p0 p1 " ++ fallback ++
          s!"\n#print axioms checked_eq{i}\n"
      else
        proofs := proofs ++
          "theorem checked_eq0 (p0 p1 : I32) : guardSignedRem p0 p1 " ++
          "(evalCalls calls [Value.signed p0,Value.signed p1] [] program0) = checkedSignedRem p0 p1 := by\n" ++
          "  rw [source_eq0]\n  exact guardSignedRem_spec p0 p1\n#print axioms checked_eq0\n"
    -- Scalar closed units need the same compositional byte witnesses as records
    -- and loops: whole-document rfl repeatedly normalizes nested encoders.
    let lemmaName := s!"program_bytes{i}"
    let (bodyLemma, nextState) := (bytesTree entry.tree).run encodingState
    encodingState := nextState
    byteProofs := byteProofs ++ s!"theorem {lemmaName} : encode {program} = {stringTerm (encode entry.tree)} := by simpa only [{program}] using {bodyLemma}\n"
    byteLemmas := byteLemmas ++ [lemmaName]
    documents := documents ++ ["(" ++ reprStr entry.callee ++ ",[" ++ String.intercalate "," (entry.parameters.map typeTerm) ++
      "]," ++ typeTerm entry.result ++ "," ++ program ++ ")"]
  let resolver := decoders ++ callDispatch callDefinition callNames
  let documentCode := (if enums.isEmpty then (match sourceTarget with
    | none => "documentWithRecords " ++ layouts
    | some target => "documentWithSourceTarget " ++ AeneasSourceTarget.term target ++ " " ++ layouts) else
      "documentWithEnumLayouts " ++ (match sourceTarget with | none => "none" | some target => "(some " ++ AeneasSourceTarget.term target ++ ")") ++ " " ++ layouts ++ " " ++ enumLayoutTerms enums) ++
    " [" ++ String.intercalate "," documents ++ "]"
  let hostTerms := hosted.map fun (calleeText, externalName, argumentTypes, returnType) =>
    "(" ++ reprStr calleeText ++ "," ++ reprStr externalName ++ "," ++ "[" ++ String.intercalate "," (argumentTypes.map typeTerm) ++ "]" ++ "," ++ typeTerm returnType ++ ")"
  let documentCode := match sourceTarget with
    | some target => if hosted.isEmpty then documentCode else
      "documentWithHosts [" ++ String.intercalate "," hostTerms ++ "] " ++
        AeneasSourceTarget.term target ++ " " ++ layouts ++ " " ++ enumLayoutTerms enums ++
        " [" ++ String.intercalate "," documents ++ "]"
    | none => documentCode
  let encapsulated := wordPayloads || scalarResults || optionInputs || recordOptions || ownedLiterals || promotedChoices || signedRem || privateProductResults || liveIndex || liveUpdate || livePair || optionResults || resultInputs || textResults
  let resultEnvelope := if taggedResults then "{\"aeneas_tagged_results\":"
    else if nestedRead then "{\"aeneas_nested_reads\":"
    else if payloadPairs then "{\"aeneas_payload_pairs\":"
    else if payloadMaps then "{\"aeneas_payload_maps\":"
    else if payloadReads then "{\"aeneas_payload_reads\":"
    else if payloadRecords then "{\"aeneas_payload_records\":"
    else if nestedPayloads then "{\"aeneas_nested_payloads\":"
    else if wordPayloads then "{\"aeneas_payload_outputs\":"
    else if boundScalarResults then "{\"aeneas_bound_scalar_results\":"
    else if scalarResults then "{\"aeneas_scalar_results\":"
    else if enumResults then "{\"aeneas_enum_results\":"
    else if ownedLiterals then "{\"aeneas_owned_literals\":"
    else if promotedChoices then "{\"aeneas_promoted_choices\":"
    else if methodGroup then "{\"guarded_word_methods\":"
    else if signedRem then "{\"guarded_signed_rem\":"
    else if freshRecords then "{\"fresh_aeneas_record\":"
    else if frontRemoval then "{\"live_aeneas_remove_front\":"
    else if realReads then "{\"live_aeneas_f64_index\":"
    else if textResults then "{\"live_aeneas_text_result\":"
    else if textReads then "{\"mixed_aeneas_text_index\":"
    else if resultReads then "{\"mixed_aeneas_result_index\":"
    else if resultInputs then "{\"live_aeneas_result_input\":"
    else if optionResults then "{\"live_aeneas_option_result\":"
    else if optionInputs then "{\"live_aeneas_option_input\":"
    else if recordOptions then "{\"live_aeneas_record_options\":"
    else if livePair then "{\"live_aeneas_pair\":"
    else if mixedReads then "{\"mixed_aeneas_index\":"
    else if borrowedWrites then "{\"mixed_aeneas_borrowed_writes\":"
    else if mixedUpdates then "{\"mixed_aeneas_update\":"
    else if liveUpdate then "{\"live_aeneas_update\":"
    else if liveIndex then "{\"live_aeneas_index\":" else privateResultPrefix
  let documentCode := if encapsulated then
      "(" ++ reprStr resultEnvelope ++ " ++ (" ++ documentCode ++ ") ++ " ++ reprStr "}" ++ ")"
    else documentCode
  let targetProof := match sourceTarget with
    | none => ""
    | some target => "theorem source_target_bytes : AeneasSourceTarget.encode " ++ AeneasSourceTarget.term target ++
      " = " ++ stringTerm (AeneasSourceTarget.encode target) ++ " := by rfl\n"
  let documentRules :=
    (if !hosted.isEmpty then "documentWithHosts,hostedSignatureJSON,enumLayoutJSON,"
      else if !enums.isEmpty then "documentWithEnumLayouts,enumLayoutJSON," else "") ++
    (if sourceTarget.isSome then "documentWithSourceTarget,source_target_bytes," else "")
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nimport AeneasScalarMatcher\nimport AeneasCalls\nimport AeneasEncoding\n" ++ (if loops then "import AeneasFunctionalLoops\n" else "") ++
    (if frontRemoval then "import AeneasFrontRemoval\n" else "") ++
    (if vectorAppend then "import AeneasVectorAppend\n" else "") ++
    (if privateRoundtrip.isEmpty && !optionResults && !checkedWords && !resultInputs && !textPresence && !state.usesLiteralIndex then "" else "import AeneasPrivateDecoders\n") ++
    "set_option Aeneas.customDoElab false\nset_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n" ++
    "open Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasCallsArtifact\n" ++ codecs ++ programs ++ resolver ++ proofs ++ encodingState.code ++ byteProofs ++ targetProof ++
    "theorem json_matches : " ++ documentCode ++ " = include_str " ++ reprStr reference ++
    (" := by\n  byte_string_prepare\n  (conv_lhs => simp only [" ++ documentRules ++ "documentWithRecords, documentMany, declarationJSON, List.map, List.isEmpty, encodeScalar," ++ String.intercalate "," byteLemmas ++ "])\n  byte_string_finish\n") ++ "end AeneasCallsArtifact\n" ++ "#print axioms AeneasCallsArtifact.json_matches\n"
  let layoutValues := records.toList.map (fun r => (r.declName.toString,r.fields.toList.map (fun f => (f.label,f.ty))))
  let declarationValues := entries.map (fun e => (e.callee,e.parameters,e.result,e.tree))
  let enumValues := enums.toList.map (fun info => (info.declName.toString,info.constructors.toList.map Prod.snd))
  let documentBytes := if enums.isEmpty then match sourceTarget with
    | none => documentWithRecords layoutValues declarationValues
    | some target => documentWithSourceTarget target layoutValues declarationValues
    else documentWithEnumLayouts sourceTarget layoutValues enumValues declarationValues
  let documentBytes := match sourceTarget with
    | some target => if hosted.isEmpty then documentBytes else
      documentWithHosts hosted target layoutValues enumValues declarationValues
    | none => documentBytes
  IO.FS.writeFile output (if encapsulated then resultEnvelope ++ documentBytes ++ "}"
    else documentBytes)
  IO.FS.writeFile certificate cert
  return 0

private def exportOne (args : List String) (sourceEnv : Option Environment := none) : IO UInt32 := do
  -- Match the complete option list before consuming any private or hosted flags.
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--generic-module"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (closedInstances := true) (inlineRecordCalls := true) (genericModule := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--closed-instances"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (closedInstances := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--payload-pairs"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (payloadReads := true) (payloadPairs := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--payload-maps"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (payloadReads := true) (payloadMaps := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--payload-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (payloadReads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--tagged-results"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (taggedResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--payload-outputs"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--nested-payload-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (nestedPayloads := true) (payloadReads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--nested-payload-outputs"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (nestedPayloads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--payload-records"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wordPayloads := true) (payloadRecords := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--word-methods"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (signedRem := true) (wordBits := true) (checkedWords := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--signed-remainder"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (signedRem := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--fresh-records"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (privateProductResults := true) (privateVectors := true) (privateOptionalRecord := true)
      (privateNestedOptionalRecord := true) (freshRecords := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--byte-controls32", header, source, leanModule] := args then
    let target ← AeneasSourceTarget.loadDecisions32 moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (byteControls := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--byte-controls64", header, source, leanModule] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (byteControls := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--fixed-decisions32", header, source, leanModule] := args then
    let target ← AeneasSourceTarget.loadDecisions32 moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (fixedDecisions32 := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--bounded-byte-slices32", header, source, leanModule] := args then
    let target ← AeneasSourceTarget.loadSlice32 moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--owned-literals"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (ownedLiterals := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--promoted-choices"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (promotedChoices := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--text-maps"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (textMaps := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--enum-results"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (privateProductResults := true) (privateEnumResult := true)
      (privateEnumMatch := true) (enumResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--signed-copy-records"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (signedCopyRecords := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--copy-projections"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (copyProjections := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--enum-helpers"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (enumHelpers := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--bound-scalar-results"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (scalarResults := true) (boundScalarResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--scalar-results"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (scalarResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--text-results"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (textResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--result-inputs"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (resultInputs := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--option-results"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (optionResults := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--wrapping-stores"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (wrappingStores := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-pair-updates"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (livePair := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--text-stores"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (textStores := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--signed-stores"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (signedStores := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--mixed-borrowed-writes"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (vectorAppend := true) (liveUpdate := true) (borrowedWrites := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--mixed-vector-updates"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (vectorAppend := true) (liveUpdate := true) (mixedUpdates := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-vector-updates"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (vectorAppend := true) (liveUpdate := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-front-removal"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (vectorAppend := true) (privateVectors := true) (privateProductResults := true) (frontRemoval := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-f64-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true) (realReads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--option-inputs"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (checkedWords := true) (optionInputs := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--record-options"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (recordOptions := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--mixed-text-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true) (borrowedText := true) (stringChoices := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--mixed-result-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true) (resultInputs := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--mixed-vector-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true) (mixedReads := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--live-vector-reads"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (liveIndex := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--literal-replacement"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (literalReplace := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls",
      "--source-target64", header, source, leanModule, "--borrowed-text", "--string-choices"] := args then
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (borrowedText := true) (stringChoices := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text", "--string-choices"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (borrowedText := true) (stringChoices := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--option-values"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (optionValues := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--checked-words"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (checkedWords := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--word-bits"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (wordBits := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--signed-casts"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (signedCasts := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--decimal-text"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (decimalText := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--format-text"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (formatText := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--parse-text"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (parseText := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--vec-macro"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (vecMacro := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--mut-string"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (mutString := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--signed-fields"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (signedFields := true)
  let hostFile := match args.reverse with
    | file :: "--host-declarations" :: _ => some file
    | _ => none
  let requestedHosts ← match hostFile with
    | some file => loadHosts file
    | none => pure []
  let args := if hostFile.isSome then args.dropLast.dropLast else args
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--source-target64",
      header, source, leanModule, "--host-optional-text"] := args then
    unless requestedHosts.length == 1 do
      throw (IO.userError "optional text queries require one authorized host declaration")
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (requestedHosts := requestedHosts) (optionalTextHost := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--source-target64",
      header, source, leanModule, "--hosted-values"] := args then
    unless requestedHosts.length == 1 || requestedHosts.length == 2 do
      throw (IO.userError "hosted values require a bounded host declaration list")
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (requestedHosts := requestedHosts) (vectorAppend := true) (hostedValues := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--source-target64",
      header, source, leanModule, "--static-text-host"] := args then
    unless requestedHosts.length == 2 do
      throw (IO.userError "static text requires the producer and sink declarations")
    let target ← AeneasSourceTarget.load moduleText header source leanModule
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
      (requestedHosts := requestedHosts) (borrowedText := true) (staticText := true)
  let hostWireRecords := args.getLast? == some "--host-wire-records"
  let args := if hostWireRecords then args.dropLast else args
  if hostWireRecords && requestedHosts.isEmpty then
    throw (IO.userError "host wire record lowering requires authorized host declarations")
  let privateNestedOptionalRecord := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-nested-optional-record"
  let args := if privateNestedOptionalRecord then args.dropLast else args
  let privateVectorIndex := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-vector-index"
  let args := if privateVectorIndex then args.dropLast else args
  let privateOptionalU32Match := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-optional-u32-match"
  let args := if privateOptionalU32Match then args.dropLast else args
  let privateOptionalRecord := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-optional-record"
  let args := if privateOptionalRecord then args.dropLast else args
  let privateStrLiterals := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-str-literals"
  let args := if privateStrLiterals then args.dropLast else args
  -- `--inline-record-calls` inlines source calls given record literals (the
  -- checker reads record results, not record parameters of helpers).
  let inlineRecordCalls := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--inline-record-calls"
  let args := if inlineRecordCalls then args.dropLast else args
  let scalarEnumMatch := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--scalar-enum-match"
  let args := if scalarEnumMatch then args.dropLast else args
  let privateEnumMatch := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-enum-match"
  let args := if privateEnumMatch then args.dropLast else args
  let privateEnumResult := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-enum-result"
  let args := if privateEnumResult then args.dropLast else args
  let privateVectorLength := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-vector-length"
  let args := if privateVectorLength then args.dropLast else args
  let privateOptionalU32 := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-optional-u32"
  let args := if privateOptionalU32 then args.dropLast else args
  let privateEnums := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-enum-parameters"
  let args := if privateEnums then args.dropLast else args
  let privateVectors := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-vector-parameters"
  let args := if privateVectors then args.dropLast else args
  let privateProductResults := args[5]? == some "--closed-calls" &&
    args.getLast? == some "--private-product-results"
  let args := if privateProductResults then args.dropLast else args
  if privateVectors && !privateProductResults then
    throw (IO.userError "private vector parameters require --private-product-results")
  if privateEnums && !privateProductResults then
    throw (IO.userError "private enum parameters require --private-product-results")
  if privateNestedOptionalRecord && !(privateOptionalRecord && privateVectors && privateProductResults) then
    throw (IO.userError "private nested optional records require private optional records and vector parameters")
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--source-target64", header, source, leanModule] := args.take 10 then
    let targetModes := args.drop 10
    let combined := targetModes == ["--borrowed-text", "--vector-append"]
    let hostedText := !requestedHosts.isEmpty && targetModes == ["--borrowed-text"]
    if targetModes.isEmpty || combined || hostedText then
      if combined && !privateProductResults then
        throw (IO.userError "combined source target and borrowed text require --private-product-results")
      let target ← AeneasSourceTarget.load moduleText header source leanModule
      return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (some target)
        (borrowedText := combined || hostedText) (vectorAppend := combined)
        (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums)
        (privateOptionalU32 := privateOptionalU32) (privateVectorLength := privateVectorLength)
        (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch) (privateStrLiterals := privateStrLiterals)
        (privateOptionalRecord := privateOptionalRecord) (privateOptionalU32Match := privateOptionalU32Match)
        (privateVectorIndex := privateVectorIndex) (privateNestedOptionalRecord := privateNestedOptionalRecord)
        (requestedHosts := requestedHosts) (hostWireRecords := hostWireRecords)
  unless requestedHosts.isEmpty do
    throw (IO.userError "functional hosts require 64-bit source target provenance")
  if privateNestedOptionalRecord then
    throw (IO.userError "private nested optional records require 64-bit source target provenance")
  if privateVectorIndex then
    throw (IO.userError "private vector index requires 64-bit source target provenance")
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--nominal-types", translation, source] := args then
    return ← exportClosed moduleText roots output certificate reference (← AeneasNominal.load moduleText translation source) sourceEnv none (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--vector-append"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv none false true (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text", "--vector-append"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv none true true (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv none true (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult) (privateEnumMatch := privateEnumMatch)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--normalized-root"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (normalizedRoot := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums || scalarEnumMatch) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult)
      (privateEnumMatch := privateEnumMatch || scalarEnumMatch) (scalarEnumMatch := scalarEnumMatch)
      (inlineRecordCalls := inlineRecordCalls)
      (privateStrLiterals := privateStrLiterals) (privateOptionalRecord := privateOptionalRecord)
      (privateOptionalU32Match := privateOptionalU32Match)
  let [moduleText, rootText, output, certificate, reference] := args
    | throw (IO.userError "usage: ExportAeneasScalar.lean MODULE ROOT OUTPUT.json CERTIFICATE.lean BYTE_REFERENCE")
  unless validName moduleText && validName rootText do throw (IO.userError "invalid module/declaration callee")
  -- Driver-only initialization: matcher metadata is read from the pinned Lean module.
  -- This IO action supplies no theorem or kernel axiom.
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let (((params,result,tree,matchers),state),_,_) ← ((do
    let info ← getConstInfo rootText.toName
    let some value := info.value? | throwError "expected definition"
    let (params,result,tree) ← declaration value info.type
    let mut matchers := []
    for declName in value.getUsedConstants do
      if (← getMatcherInfo? declName).isSome then matchers := matchers ++ [declName]
    return (params,result,tree,matchers) : ExportM (List Scalar × Scalar × Tree × List Name)).run {} |>.run {}).toIO
      {fileName := "functional scalar export",fileMap := default} {env := env}
  let records := state.records
  unless state.enums.isEmpty do throw (IO.userError "enum exports require --closed-calls whole-unit certificates")
  unless records.isEmpty do throw (IO.userError "record exports require --closed-calls whole-unit certificates")
  let names := params.zipIdx |>.map (fun (_,i) => s!"p{i}")
  let binders := params.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
  let values := params.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
  let source := "_root_." ++ rootText ++ " " ++ String.intercalate " " names
  let paramsTerm := "[" ++ String.intercalate "," (params.map typeTerm) ++ "]"
  let matcherCode := if matchers.isEmpty then "" else "scalar_expand_matchers _root_." ++ rootText ++ "\n  "
  let simpCode := matcherCode ++ "scalar_finish [program, eval, evalWith, evalExpr, castValue, narrowLongValue, AeneasScalar.WordOp.apply, evalWrapping, evalShift, AeneasScalar.ShiftOp.apply, AeneasScalar.LongCmp.apply, AeneasScalar.LongOp.apply, equalValues, evalCondition, massert, bne, Bool.beq_eq_decide_eq, _root_." ++ rootText ++ ", pure_tc_eq, bind_tc_eq, UScalar.eq_equiv_bv_eq, AeneasScalar.u32_cases, AeneasScalar.u8_cases" ++ "]"
  -- Keep the source and exact include_str claims unchanged. Simplify the
  -- tree into string fragments before asking the kernel to compare bytes.
  -- Whole-document rfl duplicates the reduction of nested branch encoders.
  let cert := "import " ++ moduleText ++ "\nimport AeneasScalarTactics\nimport AeneasEncoding\nimport AeneasScalarMatcher\nset_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\nopen Aeneas Aeneas.Std AeneasScalar\nnamespace AeneasScalarArtifact\n" ++
    "def program : Tree := " ++ term tree ++ "\n" ++
    "theorem source_eq " ++ String.intercalate " " binders ++ " :\n  eval program [" ++ String.intercalate "," values ++ "] =\n" ++
    "    (do return " ++ valueCtor result ++ " (← " ++ source ++ ")) := by\n  " ++
    simpCode ++ "\n#print axioms source_eq\n" ++
    "theorem json_matches : document " ++ reprStr rootText ++ " " ++ paramsTerm ++ " " ++ typeTerm result ++
    " program = include_str " ++ reprStr reference ++ " := by\n" ++
    "  byte_string_prepare\n" ++
    "  (conv_lhs => simp only [document, program, List.map, encodeScalar, encode_branch_bytes,\n" ++
    "    encode_bind_bytes, encode_ret_bytes, encode_add_bytes, encode_sub_bytes, encode_div_bytes, encode_rem_bytes, encode_mul_bytes,\n" ++
    "    encodeCondition_atom_bytes, encodeCondition_less_bytes, encodeCondition_greater_bytes,\n" ++
    "    encodeExpr_equal_bytes, encodeExpr_different_bytes, encodeExpr_less_bytes,\n" ++
    "    encodeExpr_greater_bytes, encodeExpr_not_bytes])\n" ++
    "  byte_string_finish\n" ++
    "#print axioms json_matches\nend AeneasScalarArtifact\n"
  IO.FS.writeFile output (document rootText params result tree)
  IO.FS.writeFile certificate cert
  return 0

namespace AeneasExport

/-- Export one request using the enclosing Lean command's loaded environment.
The generated certificate still imports and proves against its named source module. -/
def fromEnvironment (env : Environment) (args : List String) : IO UInt32 :=
  exportOne args (some env)

end AeneasExport

/- Batching reuses only the imported immutable source environment. It produces the
same individual certificates; no source theorem or byte check is cached here. -/
def main (args : List String) : IO UInt32 := do
  if let ["--batch", moduleText, requestsPath, reportPath] := args then
    unless validName moduleText do throw (IO.userError "invalid batch source module")
    let requests ← match Json.parse (← IO.FS.readFile requestsPath) >>= fromJson? (α := List (List String)) with
      | .ok requests => pure requests
      | .error message => throw (IO.userError message)
    unless !requests.isEmpty && requests.length ≤ 256 && requests.all (fun request => request.head? == some moduleText) do
      throw (IO.userError "batch requires 1..256 requests for one source module")
    unsafe enableInitializersExecution
    let environment ← importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
    let mut results := #[]
    for request in requests do
      let result ← try
        let code ← exportOne request (some environment)
        pure (Json.mkObj [("exit_code", toJson code.toNat), ("error", toJson "")])
      catch error =>
        pure (Json.mkObj [("exit_code", toJson (1 : Nat)), ("error", toJson (toString error))])
      results := results.push result
    IO.FS.writeFile reportPath (Json.compress (.arr results))
    return 0
  exportOne args
