import Lean
/- Executable admission for nominal names erased by the pinned Aeneas extraction.
This is not a proof of Charon/Aeneas extraction or the JSON decoder. -/
namespace AeneasNominal
open Lean
private def text (j : Json) (key : String) : Except String String := do
  (← j.getObjVal? key).getStr?
private def flag (j : Json) (key : String) : Except String Bool := do
  (← j.getObjVal? key).getBool?
private def array (j : Json) (key : String) : Except String (Array Json) := do
  (← j.getObjVal? key).getArr?
private def number (j : Json) (key : String) : Except String Nat := do
  (← j.getObjVal? key).getNat?
private def simpleName (s : String) : Bool :=
  s.splitOn "." |>.all (fun part => !part.isEmpty &&
    part.toList.all (fun c => decide (c.toNat < 128) && (c.isAlphanum || c == '_')) && !part.toList.head!.isDigit)
private partial def mentionsAdt (id : Nat) (j : Json) (fuel := 128) : Bool :=
  if fuel == 0 then true else
  let direct := ((j.getObjVal? "Adt").bind (number · "id")).toOption == some id
  direct || match j with
    | .arr values => values.any (fun v => mentionsAdt id v (fuel-1))
    | .obj values => values.toArray.any (fun (_,v) => mentionsAdt id v (fuel-1))
    | _ => false
-- Typed trait applicability for the pinned metadata, independent of whether
-- opaque/default/DropGlue methods survived in fun_decls. This is executable
-- admission, not a proof of the extraction/metadata join.
private inductive Applicability where
  | selected | distinct | variable
  deriving BEq
private def onlyTag (j : Json) : Except String (String × Json) := do
  let fields ← j.getObj?
  unless fields.toArray.size == 1 do throw "nominal metadata trait type must have one tag"
  return fields.toArray[0]!
-- Keep the declaration tables indexed. An omitted item is not a declaration.
private def declarations (crate : Json) (key : String) : Except String (Array Json) := do
  (← array crate key).mapM fun slot => do
    match ← onlyTag slot with
    | ("Ok", decl) => let _ ← decl.getObj?; return decl
    | ("Err", info) =>
      unless ["NotUsed", "Excluded", "Removed"].contains (← text info "reason") do
        throw "nominal metadata invalid omitted declaration"
      return .null
    | _ => throw "nominal metadata invalid declaration slot"

private def itemPath (item : Json) : Except String (Array Json) := do
  let mut node ← item.getObjVal? "name"
  let mut parts := #[]
  for _ in [:128] do
    let ("Untagged", component) ← onlyTag node | throw "nominal metadata invalid path"
    parts := parts.push (← component.getObjVal? "elem")
    node ← component.getObjVal? "parent"
    if node == .null then return parts.reverse
  throw "nominal metadata path depth exceeded"

private def typeVariable (j : Json) : Except String Unit := do
  match ← onlyTag j with
  | ("Free", value) => let _ ← value.getNat?; pure ()
  | ("Bound", value) =>
    let values ← value.getArr?
    unless values.size == 2 do throw "nominal metadata malformed bound trait variable"
    for value in values do
      let _ ← value.getNat?
      pure ()
  | _ => throw "nominal metadata unknown trait variable identity"
private def typeArguments (generics : Json) : Except String (Array Json) := do
  let fields ← generics.getObj?
  for (key, value) in fields.toArray do
    unless ["types", "regions", "const_generics", "trait_refs"].contains key do
      throw "nominal metadata unknown trait argument field"
    let _ ← value.getArr?
  match generics.getObjVal? "types" with
  | .ok values => values.getArr?
  | .error _ => return #[]
private partial def traitType (id : Nat) (known : Array (Nat × Json)) (j : Json)
    (fuel := 128) : Except String Applicability := do
  if fuel == 0 then throw "nominal metadata trait type depth exceeded"
  let ("Untagged", ty) ← onlyTag j | throw "nominal metadata expected untagged trait type"
  match ← onlyTag ty with
  | ("TypeVar", value) => typeVariable value; return .variable
  | ("Scalar", .str "Bool") => return .distinct
  | ("Scalar", integer) =>
    let ("Integer", width) ← onlyTag integer | throw "nominal metadata unknown scalar trait type"
    let ("Unsigned", value) ← onlyTag width | throw "nominal metadata unknown integer trait type"
    unless ["U8", "U16", "U32", "U64", "U128", "Usize"].contains (← value.getStr?) do
      throw "nominal metadata unknown unsigned trait type"
    return .distinct
  | ("Adt", adt) =>
    let nominal ← (number adt "id").mapError (fun _ => "nominal metadata malformed nominal trait identity")
    let builtin ← adt.getObjVal? "builtin"
    unless builtin == .null || (builtin == .str "Tuple" && nominal == 0) do
      throw "nominal metadata unknown builtin trait type"
    let declaration := known.find? (fun entry => entry.1 == nominal)
    unless builtin != .null || declaration.isSome do
      throw "nominal metadata unknown trait type identity"
    let arguments ← typeArguments (← adt.getObjVal? "generics")
    let mut selected := builtin == .null && nominal == id
    for argument in arguments do
      selected := (← traitType id known argument (fuel-1)) == .selected || selected
    if selected then return .selected
    if builtin == .null then
      if let some (_, declaration) := declaration then
        let (kind, value) ← onlyTag (← declaration.getObjVal? "kind")
        if kind == "Alias" then
          let generics ← (← declaration.getObjVal? "generics").getObj?
          unless generics.toArray.all (fun (_,value) => match value with | .arr values => values.isEmpty | _ => false) do
            throw "nominal metadata generic trait alias may cover selected record"
          return ← traitType id known value (fuel-1)
        unless (kind == "Struct" || kind == "Enum") && value.getArr?.isOk do
          throw "nominal metadata unknown nominal trait kind"
    return .distinct
  | (tag, value) =>
    unless tag == "Ref" || tag == "Array" || tag == "Slice" do
      throw "nominal metadata unknown or opaque trait type"
    let values ← value.getArr?
    unless values.size == (if tag == "Slice" then 2 else 3) do
      throw "nominal metadata malformed compound trait type"
    if tag == "Ref" then
      unless values[2]! == .str "Shared" || values[2]! == .str "Mut" do
        throw "nominal metadata unknown trait reference access"
    let inner ← traitType id known values[if tag == "Ref" then 1 else 0]! (fuel-1)
    return if inner == .selected then .selected else .distinct
private def hasTraitImplementation (id : Nat) (known : Array (Nat × Json)) (crate : Json) : Except String Bool := do
  let implementations ← (declarations crate "trait_impls").mapError
    (fun _ => "nominal metadata requires trait implementation table")
  let mut traitIds : Array Nat := #[]
  for declaration in ← declarations crate "trait_decls" do
    if declaration == .null then continue
    let identity ← number declaration "def_id"
    if traitIds.contains identity then throw "nominal metadata duplicate trait declaration identity"
    traitIds := traitIds.push identity
  let mut identities : Array Nat := #[]
  let mut selected := false
  for implementation in implementations do
    if implementation == .null then continue
    let identity ← number implementation "def_id"
    if identities.contains identity then throw "nominal metadata duplicate trait implementation identity"
    identities := identities.push identity
    let item ← implementation.getObjVal? "item_meta"
    let isLocal ← flag item "is_local"
    unless (← text implementation "src") == "Normal" do
      throw "nominal metadata unknown trait implementation source"
    let _ ← array implementation "methods"
    let traitRef ← implementation.getObjVal? "impl_trait"
    unless traitIds.contains (← number traitRef "id") do
      throw "nominal metadata unknown implemented trait identity"
    let arguments ← typeArguments (← traitRef.getObjVal? "generics")
    unless !arguments.isEmpty do throw "nominal metadata missing trait Self type"
    for index in [:arguments.size] do
      match ← traitType id known arguments[index]! with
      | .selected => selected := true
      | .variable => if index == 0 then throw "nominal metadata opaque trait Self may cover selected record"
      | .distinct => pure ()
    if isLocal then
      let generics ← (← implementation.getObjVal? "generics").getObj?
      unless generics.toArray.all (fun (_,value) => match value with | .arr values => values.isEmpty | _ => false) do
        throw "nominal metadata generic local trait may cover selected record"
  return selected
private def hasTrait (id : Nat) (functions : Array Json) : Except String Bool := do
  for fn in functions do
    if fn == .null then continue
    let item ← fn.getObjVal? "item_meta"
    unless ← flag item "is_local" do continue
    let path ← itemPath item
    let glue := path.any (fun p => ((p.getObjVal? "Builtin").bind (·.getArrVal? 0) |>.bind Json.getStr?).toOption == some "DropGlue")
    if glue then continue
    if let .ok method := (← fn.getObjVal? "src").getObjVal? "TraitImpl" then
      let args ← (← method.getObjVal? "trait_ref").getObjVal? "generics"
      let types ← array args "types"
      let some self := types[0]? | throw "missing trait Self type"
      if mentionsAdt id self then return true
  return false

-- No suffix/name guessing: join Aeneas's emitted declaration ID/name table to
-- the original LLBC table, then admit only local nongeneric empty products.
def emptyNames (moduleText : String) (translation source : Json) : Except String (Array Name) := do
  unless (← text translation "aeneas_version") == "nightly-2026.12.21-6aaefc2" &&
      (← text translation "charon_version") == "0.1.343" &&
      (← text source "charon_version") == "0.1.343" do throw "nominal metadata version mismatch"
  let crate ← source.getObjVal? "translated"
  unless (← text crate "preset") == "Aeneas" && (← text translation "crate") == (← text crate "crate_name") do
    throw "nominal metadata crate/preset mismatch"
  let functions ← declarations crate "fun_decls"
  let declarations ← declarations crate "type_decls"
  let mut ids : Array Nat := #[]
  let mut declarationsById : Array (Nat × Json) := #[]
  for declaration in declarations do
    if declaration == .null then continue
    let id ← number declaration "def_id"
    if ids.contains id then throw "duplicate nominal source type ID"
    ids := ids.push id
    declarationsById := declarationsById.push (id,declaration)
  let mut seenIds : Array Nat := #[]
  let mut seenNames : Array String := #[]
  let mut result := #[]
  for entry in ← array translation "types" do
    let id ← number entry "def_id"
    let leanName ← text entry "lean_name"
    if seenIds.contains id || seenNames.contains leanName then throw "duplicate nominal metadata type"
    seenIds := seenIds.push id
    seenNames := seenNames.push leanName
    let some (_,declaration) := declarationsById.find? (fun pair => pair.1 == id)
      | throw "unknown nominal source type ID"
    let kind ← declaration.getObjVal? "kind"
    let .ok (.arr fields) := kind.getObjVal? "Struct" | continue
    unless fields.isEmpty do continue
    let ("Struct", _) ← onlyTag kind | throw "nominal metadata expected one empty struct kind"
    let item ← declaration.getObjVal? "item_meta"
    unless (← flag entry "is_local") && (← flag item "is_local") && !(← flag item "is_extern") do continue
    let generics ← (← declaration.getObjVal? "generics").getObj?
    unless generics.toArray.all (fun (_,v) => match v with | .arr vs => vs.isEmpty | _ => false) do continue
    if ← hasTraitImplementation id declarationsById crate then continue
    -- Retain the older method consistency check as an additional refusal;
    -- completeness now comes from the required implementation table above.
    if ← hasTrait id functions then continue
    unless simpleName leanName && (← text entry "lean_file") == moduleText.toName.getString! ++ ".lean" do
      throw "nominal metadata module/name mismatch"
    let mut rustPath := #[]
    for part in ← itemPath item do
      let ident ← (← part.getObjVal? "Ident").getArr?
      let some component := ident[0]? | throw "missing nominal Rust path component"
      rustPath := rustPath.push (← component.getStr?)
    unless (← text entry "rust_name") == String.intercalate "::" rustPath.toList do
      throw "nominal metadata Rust path mismatch"
    result := result.push leanName.toName
  return result

def load (moduleText translationFile sourceFile : String) : IO (Array Name) := do
  let translation ← IO.ofExcept (Json.parse (← IO.FS.readFile translationFile))
  let source ← IO.ofExcept (Json.parse (← IO.FS.readFile sourceFile))
  IO.ofExcept (emptyNames moduleText translation source)
end AeneasNominal
