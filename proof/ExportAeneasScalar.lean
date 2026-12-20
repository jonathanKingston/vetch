import AeneasScalarTactics
import AeneasCalls
import AeneasNominal
import AeneasScalarMatcher
import Lean
import Lean.Meta.Match.MatcherApp.Basic
/- Untrusted elaborated-expression reification. A separate kernel invocation
checks source equivalence and exact interchange bytes before backend admission. -/
set_option Aeneas.customDoElab false
open Lean Lean.Meta AeneasScalar
private def head (e : Expr) (declName : Name) (arity : Nat) : Bool := e.isAppOfArity declName arity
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
  deriving Inhabited
private structure EnumInfo where
  declName : Name
  observer : Name
  constructors : Array (Name × Nat)
  deriving Inhabited
private structure ExportState where
  records : Array RecordInfo := #[]
  enums : Array EnumInfo := #[]
  optionalRecords : List Nat := []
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
private abbrev ExportM := ReaderT ExportContext (StateT ExportState MetaM)
private def getRecords : ExportM (Array RecordInfo) := return (← get).records
private def modifyRecords (f : Array RecordInfo → Array RecordInfo) : ExportM Unit :=
  modify (fun state => {state with records := f state.records})
private def getEnums : ExportM (Array EnumInfo) := return (← get).enums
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
      modifyRecords (·.push ⟨declName, ``Unit.unit, #[], true, true, false⟩)
      return .record records.size
  if e == mkConst ``Unit then return .unit
  if (← read).signedFields && e == mkConst ``Aeneas.Std.I32 then return .i32
  if ← isDefEq e (mkConst ``Aeneas.Std.U32) then return .u32
  if ← isDefEq e (mkConst ``Aeneas.Std.U8) then return .u8
  if ← isDefEq e (mkConst ``Bool) then return .bool
  if e == mkConst ``Aeneas.Std.Str && (← read).borrowedText then return .str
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
    unless payload == .u32 || payload == .u8 || payload == .bool do
      throwError "unsupported option payload type"
    return .option payload
  if (← read).privateEnumResult && head e ``Aeneas.Std.core.result.Result 2 then
    let args := e.getAppArgs
    unless args[1]! == mkConst ``Unit do throwError "private enum result requires a Unit error"
    let .enumeration id ← scalar args[0]! (fuel-1)
      | throwError "private enum result requires a checked fieldless enum success type"
    return .enumResult id
  -- General results carry fixed-width or Boolean payloads on both arms.
  if head e ``Aeneas.Std.core.result.Result 2 then
    let args := e.getAppArgs
    let ok ← scalar args[0]! (fuel-1)
    let err ← scalar args[1]! (fuel-1)
    unless [ok, err].all (fun p => p == .u32 || p == .u8 || p == .bool) do
      throwError "unsupported result payload type"
    return .result ok err
  if head e ``Aeneas.Std.alloc.vec.Vec 1 then
    let element ← scalar e.getAppArgs[0]! (fuel-1)
    let element ← match element with
      | .u32 => pure VectorElement.u32 | .u8 => pure .u8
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
      #[⟨"fst", ``Prod.fst, left⟩, ⟨"snd", ``Prod.snd, right⟩], true, false, true⟩)
    return .record records.size
  let .const declName [] := e | throwError "unsupported functional type: {e}"
  let env ← getEnv
  let some structureInfo := getStructureInfo? env declName | do
    if let .inductInfo _ ← getConstInfo declName then return ← admitEnum e declName
    throwError "unsupported or erased nominal functional type: {e}"
  let .inductInfo info ← getConstInfo declName | throwError "expected structure type"
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty &&
      info.ctors.length == 1 && structureInfo.parentInfo.isEmpty do
    throwError "unsupported generic, inherited functional record: {e}"
  let records ← getRecords
  if let some id := records.findIdx? (·.declName == declName) then
    unless records[id]!.complete do throwError "recursive functional record"
    return .record id
  unless records.size < 256 do throwError "functional record budget exceeded"
  let id := records.size
  modifyRecords (·.push ⟨declName, info.ctors.head!, #[], false, false, false⟩)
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
  modifyRecords (fun records => records.set! id ⟨declName, info.ctors.head!, fields, true, false, false⟩)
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
  | .byteLiteral _ => return .u8
  | .cast target _ => return target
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
-- Retain nominal/type reconstruction before admitting the two fixed widths.
-- This checks only already reified operands, not general source preservation.
private def matcherScalar (discrType : Expr) : ExportM Scalar := do
  let ty ← scalar discrType
  match ty with
  | .u8 | .u32 => return ty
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
  if (← read).privateStrLiterals && head e ``Aeneas.Std.toStr 2 then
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
  if head e ``Aeneas.Std.U8.ofNat 2 then
    let n := e.getAppArgs[0]!
    let n := if head n ``OfNat.ofNat 3 then n.getAppArgs[1]! else n
    let .lit (.natVal n) := n | throwError "expected u8 literal"
    if h : n < 256 then return .byteLiteral ⟨n,h⟩ else throwError "u8 literal out of range"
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
  if head e ``Aeneas.Std.UScalar.cast 3 then
    let args := e.getAppArgs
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
      let layout := (← getRecords)[id]!
      return .record id (← a.toList.zipIdx.mapM (fun (arg,index) => expression ctx (fuel-1) arg (some layout.fields[index]!.ty)))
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
    return .less left right
  if head e ``GT.gt 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    return .greater left right
  if head e ``LE.le 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
    return .lessEqual left right
  if head e ``GE.ge 4 then
    let left ← expression ctx (fuel-1) a[2]!
    let right ← expression ctx (fuel-1) a[3]!
    refuseCollectionComparison ctx left right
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
    return .less left right
  if head e ``GT.gt 4 then
    let left ← expression ctx fuel a[2]!
    let right ← expression ctx fuel a[3]!
    refuseCollectionComparison ctx left right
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

private partial def reify (ctx : List (Option (ScalarExpr × Scalar))) (locals fuel : Nat) (e : Expr) (returning := false) (calls := false) (expected : Option Scalar := none) : ExportM Tree := do
  if fuel == 0 then throwError "functional tree depth exceeded"
  let e := e.consumeMData
  let a := e.getAppArgs
  if head e ``Aeneas.Std.Slice.index_usize 3 then
    unless (← scalar a[0]!) == .u8 do throwError "expected Slice U8 index element"
    let slice ← expression ctx (fuel-1) a[1]! (some .bytes)
    let index ← expression ctx (fuel-1) a[2]! (some .usize)
    unless (← operandType ctx slice) == .bytes && (← operandType ctx index) == .usize do
      throwError "slice index operand type mismatch"
    return .byteSliceGet slice index
  if let some body := uncurryApplication e then
    return ← reify ctx locals (fuel-1) body returning calls expected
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
      if head discrType ``Aeneas.Std.core.result.Result 2 && !(← read).privateEnumResult then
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
  if returning then return .ret (← expression ctx fuel e expected)
  if head e ``Aeneas.Std.lift 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  if head e ``Aeneas.Std.Result.ok 2 then return ← reify ctx locals (fuel-1) a[1]! true calls (expected.or (some (← scalar a[0]!)))
  if head e ``Bind.bind 6 || head e ``Aeneas.Std.bind 4 then
    let value := if head e ``Bind.bind 6 then a[4]! else a[2]!
    let continuation := if head e ``Bind.bind 6 then a[5]! else a[3]!
    let alpha := if head e ``Bind.bind 6 then a[2]! else a[0]!
    let .lam _ binderType body .default := continuationLambda alpha continuation | throwError "expected explicit scalar bind continuation"
    if head value ``Aeneas.Std.massert 2 then
      unless ← isDefEq binderType (mkConst ``Unit) do throwError "expected assertion unit continuation"
      return .bind .unit
        (← branchPredicate Tree.branch ctx fuel value.getAppArgs[0]! (.ret .unit) .assertFail true)
        (← reify (some (.local locals,.unit) :: ctx) (locals+1) (fuel-1) body false calls expected)
    unless ← isDefEq alpha binderType do throwError "functional bind signature mismatch"
    let ty ← scalar alpha
    return .bind ty (← reify ctx locals (fuel-1) value false calls (some ty)) (← reify (some (.local locals,ty) :: ctx) (locals+1) (fuel-1) body false calls expected)
  if head e ``HAdd.hAdd 6 || head e ``HSub.hSub 6 then
    unless (← isDefEq a[0]! (mkConst ``Aeneas.Std.U32)) && (← isDefEq a[1]! (mkConst ``Aeneas.Std.U32)) do
      throwError "checked arithmetic is currently limited to u32"
    let left ← expression ctx fuel a[4]!
    let right ← expression ctx fuel a[5]!
    return if head e ``HAdd.hAdd 6 then .add left right else .sub left right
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
    let index ← expression ctx fuel a[5]! (some .usize)
    unless (← operandType ctx vector) == vectorType && (← operandType ctx index) == .usize do
      throwError "functional Vec::index operand type mismatch"
    return .vectorIndex element vector index
  if (← read).vectorAppend && head e ``Aeneas.Std.alloc.vec.Vec.push 3 then
    let vectorType ← scalar (mkApp (mkConst ``Aeneas.Std.alloc.vec.Vec [.zero]) a[0]!)
    let .vector element := vectorType | throwError "expected typed functional Vec::push"
    unless expected == some vectorType do throwError "functional Vec::push result type mismatch"
    let vector ← expression ctx fuel a[1]! (some vectorType)
    let value ← expression ctx fuel a[2]! (some (elementScalar element))
    unless (← operandType ctx vector) == vectorType && (← operandType ctx value) == elementScalar element do
      throwError "functional Vec::push operand type mismatch"
    return .vectorAppend element vector value
  if (← read).borrowedText && a.size == 1 then
    if let .const callee [] := e.getAppFn then
      if let some op ← borrowedTextCall callee then
        let operand ← expression ctx fuel a[0]! (some op.input)
        unless (← operandType ctx operand) == op.input && expected == some op.result do
          throwError "functional borrowed text operation type mismatch"
        return .text op operand
  if calls then
    let .const callee [] := e.getAppFn | do
      if (← read).borrowedText || (← read).privateVectorLength then
        if let .const called _ := e.getAppFn then
          throwError "expected monomorphic direct functional call: {called}"
      throwError "expected monomorphic direct functional call"
    let mut signature := (← getConstInfo callee).type
    let mut arguments := []
    for arg in a do
      let .forallE _ ty rest .default := signature | throwError "functional call signature mismatch"
      arguments := arguments ++ [← expression ctx fuel arg (some (← scalar ty))]
      signature := rest.instantiate1 arg
    return .call callee.toString arguments
  throwError "unsupported functional operation/effect: {e}"
private def elementTerm : VectorElement → String
  | .u32 => ".u32" | .u8 => ".u8" | .bool => ".bool" | .string => ".string"
  | .record id => s!"(.record {id})"
private def typeTerm : Scalar → String
  | .i32 => ".i32"
  | .unit => ".unit" | .u8 => ".u8" | .u32 => ".u32" | .usize => ".usize" | .bytes => ".bytes"
  | .bool => ".bool" | .str => ".str" | .string => ".string" | .record id => s!"(.record {id})"
  | .vector element => s!"(.vector {elementTerm element})"
  | .enumeration id => s!"(.enumeration {id})"
  | .optionalU32 => ".optionalU32"
  | .optionalRecord id => s!"(.optionalRecord {id})"
  | .enumResult id => s!"(.enumResult {id})"
  | .option payload => s!"(.option {typeTerm payload})"
  | .result ok err => s!"(.result {typeTerm ok} {typeTerm err})"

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
  | .byteLiteral v => s!"(.byteLiteral ⟨{v.val}, by decide⟩)"
  | .cast target value => s!"(.cast {typeTerm target} {termExpr value})"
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

private def textOpTerm : TextOp → String
  | .isEmpty => ".isEmpty"
  | .toOwned => ".toOwned"
  | .asStr => ".asStr"
  | .trim => ".trim"

private def termCondition : Condition → String
  | .atom a => s!"(.atom {termExpr a})"
  | .less a b => s!"(.less {termExpr a} {termExpr b})"
  | .greater a b => s!"(.greater {termExpr a} {termExpr b})"

mutual
private def term : Tree → String
  | .ret a => s!"(.ret {termExpr a})"
  | .add a b => s!"(.add {termExpr a} {termExpr b})"
  | .sub a b => s!"(.sub {termExpr a} {termExpr b})"
  | .vectorIndex element vector index =>
    s!"(.vectorIndex {elementTerm element} {termExpr vector} {termExpr index})"
  | .vectorAppend element vector value =>
    s!"(.vectorAppend {elementTerm element} {termExpr vector} {termExpr value})"
  | .text op operand => s!"(.text {textOpTerm op} {termExpr operand})"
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
  | .i32 => "I32"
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
private def elementValueCtor : VectorElement → String
  | .u32 => "Value.uint" | .u8 => "Value.byte" | .bool => "Value.boolean" | .string => "Value.string"
  | .record id => s!"encodeRecord{id}"
private def valueCtor : Scalar → String
  | .i32 => "Value.signed"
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
private partial def declaration (e t : Expr) (params : List Scalar := []) (calls := false) : ExportM (List Scalar × Scalar × Tree) := do
  match e.consumeMData, t.consumeMData with
  | .lam _ ty body .default, .forallE _ signatureTy rest .default =>
      unless ← isDefEq ty signatureTy do throwError "source parameter signature mismatch"
      declaration body rest (params ++ [← scalar signatureTy]) calls
  | body, result =>
      unless head result ``Aeneas.Std.Result 1 do throwError "expected Result scalar"
      let resultType ← scalar result.getAppArgs[0]!
      return (params, resultType, ← reify ((params.zipIdx).map (fun (ty,i) => some (ScalarExpr.param i,ty))).reverse 0 64 body false calls (some resultType))
private def validName (s : String) : Bool :=
  s.splitOn "." |>.all (fun p => !p.isEmpty && p.toList.all (fun c => c.isAscii && (c.isAlphanum || c == '_')) && !p.toList.head!.isDigit)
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
  | .branch _ yes no => hasOptionMatch yes || hasOptionMatch no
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
private partial def equationBody (callee : Name) (type : Expr) (depth := 0) : MetaM Expr := do
  match type.consumeMData with
  | .forallE binder ty rest info => return .lam binder ty (← equationBody callee rest (depth+1)) info
  | eq =>
      unless head eq ``Eq 3 do throwError "expected source unfolding equality"
      let lhs := eq.getAppArgs[1]!
      unless lhs.getAppFn == mkConst callee && lhs.getAppArgs.toList == (List.range depth).reverse.map Expr.bvar do
        throwError "unfolding equation does not preserve source signature positions"
      return eq.getAppArgs[2]!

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

private partial def hostedTypes (wireRecords : Bool) (signature : Expr) (parameters : List Scalar := []) :
    ExportM (List Scalar × Scalar) := do
  if let .forallE _ ty rest .default := signature then
    unless !rest.hasLooseBVars do throwError "dependent opaque host signature"
    hostedTypes wireRecords rest (parameters ++ [← scalar ty])
  else
    unless head signature ``Aeneas.Std.Result 1 do throwError "functional host requires Result"
    let result ← scalar signature.getAppArgs[0]!
    match result with
    | .optionalRecord _ =>
      unless wireRecords do
        throwError "optional record host results require --host-wire-records"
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
  enumCodecs : List Nat := []
  optionalRecordCodecs : List Nat := []

private def vectorDecoderName : VectorElement → String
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
    (privateVectors privateEnums : Bool) (fuel := 256) (optionalRecords := false) : IO ParameterPlan := do
  if fuel == 0 then throw (IO.userError "record codec depth exceeded")
  match ty with
  | .enumResult _ => throw (IO.userError "functional enum result parameters require a separate decoder")
  | .option _ => throw (IO.userError "Aeneas option parameters are outside current admission")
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
    (plans.flatMap (·.vectorCodecs)).eraseDups.map (fun element => vectorDecoderName element ++ "_roundtrip") ++
    (plans.flatMap (·.enumCodecs)).eraseDups.map (fun id => enumDecoderName id ++ "_roundtrip") ++
    (plans.flatMap (·.optionalRecordCodecs)).eraseDups.map (fun id => optionalRecordDecoderName id ++ "_roundtrip")

private def decodePattern (records : Array RecordInfo) (ty : Scalar) (stem : String) :
    IO (String × String) := do
  let plan ← parameterPlan records ty stem false false
  return (plan.pattern, plan.source)

private def codecDefinitions (records : Array RecordInfo) : IO String := do
  let mut emitted : List Nat := []
  let mut code := ""
  while emitted.length < records.size do
    let before := emitted.length
    for id in [:records.size] do
      let record := records[id]!
      let ready := record.fields.all (fun f => match f.ty with | .record nested | .vector (.record nested) => emitted.contains nested | _ => true)
      if !emitted.contains id && ready then
        let values := record.fields.toList.map (fun f => valueCtor f.ty ++ " (_root_." ++ f.projection.toString ++ " value)")
        let binder := if record.fields.isEmpty then "_value" else "value"
        code := code ++ s!"def encodeRecord{id} ({binder} : {typeName records (.record id)}) : Value := Value.record {id} [" ++ String.intercalate "," values ++ "]\n"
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

private def optionalRecordDecoderDefinitions (records : Array RecordInfo) (ids : List Nat) : IO String := do
  let mut code := ""
  for id in ids do
    let (pattern,value) ← decodePattern records (.record id) "p"
    let payload := s!"decodeOptionalPayload{id}"
    let optional := optionalRecordDecoderName id
    let ty := typeName records (.record id)
    code := code ++ s!"def {payload} : Value → Option {ty}\n  | {pattern} => some {value}\n  | _ => none\n" ++
      s!"theorem {payload}_roundtrip (value : {ty}) : {payload} (encodeRecord{id} value) = some value := by cases value; rfl\n" ++
      s!"theorem {payload}_sound (value : Value) (row : {ty}) (decoded : {payload} value = some row) : encodeRecord{id} row = value := by\n" ++
      s!"  scalar_decoder_sound value decoded {payload}\n" ++
      s!"def {optional} : Value → Option (Option {ty}) := AeneasPrivateDecoders.decodeOptionalRecord {id} {payload}\n" ++
      s!"theorem {optional}_roundtrip (value : Option {ty}) : {optional} (encodeOptionRecord{id} value) = some value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeOptionalRecord_roundtrip {id} encodeRecord{id} {payload} {payload}_roundtrip value\n" ++
      s!"theorem {optional}_sound (value : Value) (item : Option {ty}) (decoded : {optional} value = some item) : encodeOptionRecord{id} item = value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeOptionalRecord_sound {id} encodeRecord{id} {payload} {payload}_sound value item decoded\n" ++
      s!"#print axioms {optional}_roundtrip\n#print axioms {optional}_sound\n"
  return code

private def enumCodecDefinitions (enums : Array EnumInfo) : String := Id.run do
  let mut code := ""
  for id in [:enums.size] do
    let info := enums[id]!
    code := code ++ s!"abbrev EnumType{id} := _root_.{info.declName}\n" ++
      s!"def encodeEnum{id} (value : EnumType{id}) : Value := Value.enumeration {id} " ++
      s!"(@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer} value)\n" ++
      s!"def readEnum{id} (value : EnumType{id}) : U32 := " ++
      s!"@Aeneas.Std.Discriminant.read_discriminant _root_.{info.declName} U32 _root_.{info.observer} value\n" ++
      s!"theorem enum_tag{id} (value : EnumType{id}) : evalEnumTag {id} (encodeEnum{id} value) = some (Value.uint (readEnum{id} value)) := by simp [evalEnumTag, encodeEnum{id}, readEnum{id}]\n"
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
    (expanded hosted : Bool) : IO String := do
  let mut code := ""
  for element in elements do
    let ty := elementScalar element
    let label := vectorDecoderName element
    let checkedElement := label ++ "Element"
    let (pattern, value) ← decodePattern records ty "item"
    let encoder := elementValueCtor element
    let elementType := typeName records ty
    let vectorType := typeName records (.vector element)
    let term := elementTerm element
    code := code ++
      s!"def {checkedElement} : Value → Option {elementType}\n  | {pattern} => some {value}\n  | _ => none\n" ++
      s!"theorem {checkedElement}_roundtrip (item : {elementType}) :\n  {checkedElement} ({encoder} item) = some item := by\n" ++
        calleeProof records [(ty,"item")] ++
      s!"theorem {checkedElement}_sound (value : Value) (item : {elementType}) (decoded : {checkedElement} value = some item) :\n" ++
      s!"  {encoder} item = value := by\n  scalar_decoder_sound value decoded {checkedElement}\n" ++
      s!"def {label} : Value → Option {vectorType} := AeneasPrivateDecoders.decodeVector {term} {checkedElement}\n" ++
      s!"theorem {label}_roundtrip (vec : {vectorType}) :\n  {label} (encodeVector {term} {encoder} vec) = some vec :=\n" ++
      s!"  AeneasPrivateDecoders.decodeVector_roundtrip {term} {encoder} {checkedElement} {checkedElement}_roundtrip vec\n" ++
      s!"theorem {label}_sound (value : Value) (vec : {vectorType}) (decoded : {label} value = some vec) :\n" ++
      s!"  encodeVector {term} {encoder} vec = value :=\n" ++
      s!"  AeneasPrivateDecoders.decodeVector_sound {term} {encoder} {checkedElement} {checkedElement}_sound value vec decoded\n" ++
      s!"#print axioms {label}_roundtrip\n#print axioms {label}_sound\n"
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
    | .add a b => pure ("encode_add_bytes", [← bytesExpr a, ← bytesExpr b])
    | .sub a b => pure ("encode_sub_bytes", [← bytesExpr a, ← bytesExpr b])
    | .vectorIndex _ vector index => pure ("encode_vectorIndex_bytes", [← bytesExpr vector, ← bytesExpr index])
    | .vectorAppend _ vector value => pure ("encode_vectorAppend_bytes", [← bytesExpr vector, ← bytesExpr value])
    | .text _ operand => pure ("encode_text_bytes", [← bytesExpr operand])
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
  | .byteLiteral n => s!"({n.val}#u8)"
  | .byteSliceLength slice => "(Aeneas.Std.Slice.len " ++ sourceOperand records params locals slice ++ ")"
  | .vectorLength _ vector => "(Aeneas.Std.alloc.vec.Vec.len " ++ sourceOperand records params locals vector ++ ")"
  | .cast target value => "(Aeneas.Std.UScalar.cast " ++ (match target with | .u8 => ".U8" | .u32 => ".U32" | .usize => ".Usize" | _ => "unsupported") ++ " " ++ sourceOperand records params locals value ++ ")"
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
private def sourceProofTactic (tree : Tree) (program : String) (simps : List String) : String :=
  let fallback := "  scalar_finish [" ++ String.intercalate "," simps ++ "]\n"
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
    (parameters : List ParameterPlan) (result : Scalar) : String :=
  let patterns := String.intercalate "," (parameters.map (·.pattern))
  let arguments := String.intercalate " " (parameters.map (·.source))
  let checks := (parameters.flatMap (·.checks)).map DecodeCheck.binding
  let unpack := if checks.isEmpty then " " else "\n    " ++ String.intercalate "\n    " checks ++ "\n    "
  definition ++ s!" callDecoder{index} : CallResolver\n  | " ++ reprStr callee ++
    ", [" ++ patterns ++ "] => do" ++ unpack ++
    "return " ++ valueCtor result ++ " (← _root_." ++ callee ++ " " ++ arguments ++ ")\n" ++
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

private def exportClosed (moduleText rootsText output certificate reference : String) (nominals : Array Name := #[]) (sourceEnv : Option Environment := none)
    (sourceTarget : Option AeneasSourceTarget.Header := none) (borrowedText := false)
    (vectorAppend := false) (privateProductResults := false) (privateVectors := false)
    (privateEnums := false) (privateOptionalU32 := false) (privateVectorLength := false)
    (privateEnumResult := false) (privateEnumMatch := false) (privateStrLiterals := false)
    (privateOptionalRecord := false) (privateOptionalU32Match := false) (privateVectorIndex := false)
    (privateNestedOptionalRecord := false)
    (requestedHosts : List RequestedHost := []) (hostWireRecords := false)
    (signedFields := false) (stringChoices := false) (scalarEnumMatch := false) : IO UInt32 := do
  if hostWireRecords && requestedHosts.isEmpty then
    throw (IO.userError "host wire record lowering requires authorized host declarations")
  if !requestedHosts.isEmpty && sourceTarget.isNone then
    throw (IO.userError "functional hosts require 64-bit source target provenance")
  if privateVectorIndex && !privateProductResults then
    throw (IO.userError "private vector index requires --private-product-results")
  if privateOptionalU32Match && !(privateOptionalU32 && privateProductResults) then
    throw (IO.userError "private optional u32 matching requires --private-optional-u32 and --private-product-results")
  if privateOptionalRecord && !privateProductResults then
    throw (IO.userError "private optional record requires --private-product-results")
  if privateStrLiterals && !(borrowedText && privateProductResults) then
    throw (IO.userError "private str literals require --borrowed-text and --private-product-results")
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
  let privateOptionalRecord := privateOptionalRecord || hostWireRecords
  let privateNestedOptionalRecord := privateNestedOptionalRecord || hostWireRecords
  let roots := rootsText.splitOn ","
  unless validName moduleText && !roots.isEmpty && roots.all validName && roots.eraseDups.length == roots.length do
    throw (IO.userError "invalid/duplicate closed scalar roots")
  unsafe enableInitializersExecution
  let env ← match sourceEnv with
    | some environment => pure environment
    | none => importModules #[{module := moduleText.toName}] {} 0 (loadExts := true)
  let (((entries, hosted),state),_,_) ← ((do
    let mut pending := roots
    let mut entries : List ClosedDeclaration := []
    let mut hosted : List HostedSignature := []
    let mut index := 0
    while index < pending.length do
      if pending.length > 256 then throwError "functional function budget exceeded"
      let callee := pending[index]!.toName
      let environment ← getEnv
      let some owner := environment.getModuleIdxFor? callee | throwError "source declaration has no imported owner"
      unless environment.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throwError "callee is outside selected source module: {callee}"
      let info ← getConstInfo callee
      unless info.levelParams.isEmpty do throwError "polymorphic source declaration"
      let some eqn ← getUnfoldEqnFor? callee (nonRec := true) |
        if privateOptionalRecord then throwError "source has no unfolding theorem: {callee}"
        else throwError "source has no unfolding theorem"
      let body ← equationBody callee (← getConstInfo eqn).type
      unless ← isDefEq (← inferType body) info.type do throwError "source unfolding signature mismatch"
      let (params,result,tree,loopInfo) ← declarationWithLoops moduleText.toName body info.type
      let mut matchers := []
      let mut textCalls := []
      for used in body.getUsedConstants do
        if (← getMatcherInfo? used).isSome then matchers := matchers ++ [used]
        if borrowedText && (← borrowedTextCall used).isSome then
          unless validName used.toString do throwError "invalid borrowed text source name"
          textCalls := textCalls ++ [used]
      entries := entries ++ [⟨callee.toString, params, result, tree, eqn, matchers, textCalls, loopInfo⟩]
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
            let (parameters, result) ← hostedTypes hostWireRecords host.type
            hosted := hosted ++ [(dependency, requested.externalName, parameters, result)]
        else unless pending.contains dependency do
          pending := pending ++ [dependency]
      index := index+1
    unless hosted.length == requestedHosts.length do throwError "unused functional host declaration"
    return (entries, hosted) : ExportM (List ClosedDeclaration × List HostedSignature)).run ⟨nominals,sourceTarget,borrowedText,vectorAppend,privateOptionalU32,privateVectorLength,privateEnumResult,privateEnumMatch,privateStrLiterals,privateOptionalRecord,privateOptionalU32Match,privateVectorIndex,privateNestedOptionalRecord,signedFields⟩ |>.run {}).toIO
      {fileName := "closed functional scalar export",fileMap := default} {env := env}
  let records := state.records
  let enums := state.enums
  if stringChoices then
    -- The public projection copies immutable contents. Neither branch may
    -- compute a new slice, call a helper or escape an intermediate borrow.
    let refuse := IO.userError "expected a closed choice between borrowed text parameters"
    unless borrowedText && entries.length == roots.length && hosted.isEmpty &&
        records.isEmpty && enums.isEmpty do throw refuse
    for entry in entries do
      let .branch (.atom (.param flag)) (.ret (.param yes)) (.ret (.param no)) := entry.tree
        | throw refuse
      let ps := entry.parameters
      unless entry.result == .str && entry.loopInfo.isNone && ps.length == 3 &&
          ps.count .str == 2 && ps[flag]? == some .bool &&
          ps[yes]? == some .str && ps[no]? == some .str do throw refuse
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
    if !privateProductResults && (isOptionalRecord entry.result || entry.parameters.any isOptionalRecord) then
      throw (IO.userError "public Aeneas optional records are outside current admission")
    if (!privateProductResults && hasProduct records entry.result) ||
        entry.parameters.any (hasProduct records) then
      throw (IO.userError "public product signatures are outside current admission")
  for entry in entries.take roots.length do
    if entry.parameters.contains .usize || entry.result == .usize || entry.result == .bytes then
      throw (IO.userError "public Aeneas usize/slice results are outside current admission")
  for entry in entries.take roots.length do
    if !stringChoices && entry.result == .str then
      throw (IO.userError "public borrowed string results are outside current admission")
  for record in records do
    if record.fields.any (fun field => match field.ty with | .optionalRecord _ => true | _ => false) then
      throw (IO.userError "functional optional record fields require separate lowering")
    if record.fields.any (fun field => field.ty == .str) then
      throw (IO.userError "functional borrowed string fields are outside current admission")
    if record.fields.any (fun field => field.ty == .usize || field.ty == .bytes) then
      throw (IO.userError "pointer-aware Aeneas aggregate fields are outside current admission")
  -- Options are admitted as results, constructors and matches in loop-free
  -- bodies only: no option parameters, record fields or loop states yet.
  for entry in entries do
    if entry.parameters.any isOption then
      throw (IO.userError "Aeneas option parameters are outside current admission")
    if entry.loopInfo.isSome && (isOption entry.result || hasOptionMatch entry.tree ||
        ((encode entry.tree).splitOn "{\"option\":").length > 1) then
      throw (IO.userError "Aeneas options in loops are outside current admission")
  for record in records do
    if record.fields.any (fun field => isOption field.ty) then
      throw (IO.userError "Aeneas option record fields are outside current admission")
  -- Results likewise: results, constructors and matches in loop-free bodies.
  for entry in entries do
    if entry.parameters.any isResult then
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
  for info in enums do
    unless validName info.declName.toString && validName info.observer.toString &&
        info.constructors.all (fun row => validName row.1.toString) do
      throw (IO.userError "unsupported functional enum name")
    let observedNames := #[info.declName, info.observer] ++ info.constructors.map Prod.fst
    for observedName in observedNames do
      let some owner := env.getModuleIdxFor? observedName | throw (IO.userError "enum observation has no source owner")
      unless env.header.moduleNames[owner.toNat]? == some moduleText.toName do
        throw (IO.userError "enum observation is outside selected source module")
  let plans ← entries.mapM fun entry => entry.parameters.zipIdx |>.mapM fun (ty,index) =>
    parameterPlan records ty s!"p{index}" privateVectors privateEnums (optionalRecords := hostWireRecords)
  let hostPlans ← hosted.mapM fun (_, _, parameters, _) =>
    parameters.zipIdx |>.mapM fun (ty, index) => parameterPlan records ty s!"h{index}" true false
  let loopPlans ← entries.mapM fun entry => entry.loopInfo.mapM fun info =>
    parameterPlan records info.result "result" privateVectors privateEnums (optionalRecords := hostWireRecords)
  let decoderPlans := plans.flatten ++ loopPlans.filterMap id
  let decodedVectors := ((decoderPlans ++ hostPlans.flatten).flatMap (·.vectorCodecs)).eraseDups
  let decodedEnums := (decoderPlans.flatMap (·.enumCodecs)).eraseDups
  let decodedOptions := (decoderPlans.flatMap (·.optionalRecordCodecs)).eraseDups
  let expandedVectorProofs := privateNestedOptionalRecord || (vectorAppend && (privateVectorLength || privateVectorIndex))
  let privateRoundtrip :=
    decodedVectors.map (fun element => vectorDecoderName element ++ "_roundtrip") ++
    decodedEnums.flatMap (fun id => (enumDecoderName id ++ "_roundtrip") ::
      (List.range enums[id]!.constructors.size).map (enumLiteralDecoderName id)) ++
    decodedOptions.map (fun id => optionalRecordDecoderName id ++ "_roundtrip")
  let codecs := enumCodecDefinitions enums ++
    (if privateEnumResult then enumResultCodecDefinitions enums else "") ++
    (if privateEnumMatch then enumMatchDefinitions enums else "") ++ (← codecDefinitions records) ++
    (← optionalRecordCodecDefinitions records state.optionalRecords privateNestedOptionalRecord) ++
    (← optionalRecordDecoderDefinitions records decodedOptions) ++
    (← privateVectorDefinitions records decodedVectors expandedVectorProofs (!hosted.isEmpty)) ++ privateEnumDefinitions enums decodedEnums
  let mappedVectorRules := if expandedVectorProofs then
      "AeneasScalar.evalVectorLength_mapped" ::
        decodedVectors.map (fun element => vectorDecoderName element ++ "_roundtrip_mapped")
    else []
  let codecNames := (List.range records.size).map (fun id => s!"encodeRecord{id}") ++ (enums.toList.zipIdx.flatMap (fun (info,id) => (List.range info.constructors.size).map (fun index => s!"enum_observe{id}_{index}")))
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
    let program := s!"program{i}"
    programs := programs ++ s!"def {program} : Tree := {term entry.tree}\n"
    let names := entry.parameters.zipIdx |>.map (fun (_,j) => s!"p{j}")
    let binders := entry.parameters.zip names |>.map (fun (ty,p) => s!"({p} : {typeName records ty})")
    let values := entry.parameters.zip names |>.map (fun (ty,p) => s!"{valueCtor ty} {p}")
    let source := "_root_." ++ entry.callee ++ " " ++ String.intercalate " " names
    let index := hosted.length + i
    decoders := decoders ++ callDecoder callDefinition index entry.callee parameters entry.result
    let calleeFinish := if parameters.all (·.checks.isEmpty) then
        s!"exact (calls_lookup{index} _).trans (by rfl)\n"
      else
        "simp only [" ++ String.intercalate "," ([s!"calls_lookup{index}", s!"callDecoder{index}"] ++
          aggregateRoundtripRules parameters) ++ "]\n"
    let callRules ← (callees entry.tree).eraseDups.mapM fun calleeName => do
      let some index := callNames.findIdx? (· == calleeName)
        | throw (IO.userError "missing checked resolver declaration")
      pure [s!"calls_lookup{index}", s!"callDecoder{index}"]
    let observationRules := (List.range enums.size).flatMap (fun id =>
      [s!"enum_tag{id}", s!"readEnum{id}"])
    let textCalls := (entry.textCalls ++ (entry.loopInfo.map (·.textCalls)).getD []).eraseDups
    let textAliases := textCalls.filterMap fun aliasDecl =>
      if aliasDecl.getPrefix.toString == "AeneasBorrowedText" then none else some ("_root_." ++ aliasDecl.toString)
    let simps := [program] ++ callRules.flatten ++ ["evalCalls","evalArguments","evalExpr","equalValues","evalCondition","castValue",
      "Aeneas.Std.lift","massert","bne","Bool.beq_eq_decide_eq","pure_tc_eq","bind_tc_eq","UScalar.eq_equiv_bv_eq","AeneasScalar.u32_cases","AeneasScalar.u8_cases","AeneasScalar.unit_eta"] ++
      codecNames ++ observationRules ++
      (if textCalls.isEmpty then [] else "evalText" :: textAliases) ++
      privateRoundtrip ++ mappedVectorRules ++
      (if hosted.isEmpty then [] else decodedVectors.map (fun element => vectorDecoderName element ++ "_empty")) ++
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
      (if vectorAppend then ["evalVectorAppend","encodeVector","AeneasVectorAppend.push_bounded",
        "Aeneas.Std.alloc.vec.Vec.from_val","List.map_append","List.map_cons","List.map_nil",
        "List.length_append","List.length_nil","List.length_cons","List.nil_append","U32.max_eq",
        "Nat.reduceLT","Nat.reduceAdd","Nat.zero_add","ne_self_iff_false","ite_false","ite_true"] else []) ++
      (if records.any (·.product) then ["Aeneas.Std.uncurry"] else []) ++ ["List.mapM", "List.mapM.loop"] ++
      (if entries.any (fun e => isOption e.result || hasOptionMatch e.tree) then ["AeneasScalar.encodeOption"] else []) ++
      (if entries.any (fun e => isResult e.result || hasResultMatch e.tree) then
        ["AeneasScalar.encodeResult"] else [])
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
          "  conv_rhs => rw [_root_." ++ entry.equation.toString ++ "]\n"
        else "  scalar_expand_matchers _root_." ++ entry.callee ++ "\n"
      proofs := proofs ++ "theorem source_eq" ++ toString i ++ " " ++ String.intercalate " " binders ++
        " :\n  evalCalls calls [" ++ String.intercalate "," values ++ "] [] " ++ program ++
        " = (do return " ++ valueCtor entry.result ++ " (← " ++ source ++ ")) := by\n" ++
        unfold ++ sourceProofTactic entry.tree program simps ++
        "#print axioms source_eq" ++ toString i ++ "\n"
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
  let documentCode := if privateProductResults then
      "(" ++ reprStr privateResultPrefix ++ " ++ (" ++ documentCode ++ ") ++ " ++ reprStr "}" ++ ")"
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
    (if vectorAppend then "import AeneasVectorAppend\n" else "") ++
    (if privateRoundtrip.isEmpty then "" else "import AeneasPrivateDecoders\n") ++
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
  IO.FS.writeFile output (if privateProductResults then privateResultPrefix ++ documentBytes ++ "}"
    else documentBytes)
  IO.FS.writeFile certificate cert
  return 0

private def exportOne (args : List String) (sourceEnv : Option Environment := none) : IO UInt32 := do
  -- Match the complete option list before consuming any private or hosted flags.
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--borrowed-text", "--string-choices"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv
      (borrowedText := true) (stringChoices := true)
  if let [moduleText, roots, output, certificate, reference, "--closed-calls", "--signed-fields"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (signedFields := true)
  let hostFile := match args.reverse with
    | file :: "--host-declarations" :: _ => some file
    | _ => none
  let requestedHosts ← match hostFile with
    | some file => loadHosts file
    | none => pure []
  let args := if hostFile.isSome then args.dropLast.dropLast else args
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
  if let [moduleText, roots, output, certificate, reference, "--closed-calls"] := args then
    return ← exportClosed moduleText roots output certificate reference #[] sourceEnv (privateProductResults := privateProductResults) (privateVectors := privateVectors) (privateEnums := privateEnums) (privateOptionalU32 := privateOptionalU32)
      (privateVectorLength := privateVectorLength) (privateEnumResult := privateEnumResult)
      (privateEnumMatch := privateEnumMatch || scalarEnumMatch) (scalarEnumMatch := scalarEnumMatch)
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
  let simpCode := matcherCode ++ "scalar_finish [program, eval, evalWith, evalExpr, equalValues, evalCondition, massert, bne, Bool.beq_eq_decide_eq, _root_." ++ rootText ++ ", pure_tc_eq, bind_tc_eq, UScalar.eq_equiv_bv_eq, AeneasScalar.u32_cases, AeneasScalar.u8_cases" ++ "]"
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
    "    encode_bind_bytes, encode_ret_bytes, encode_add_bytes, encode_sub_bytes,\n" ++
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
