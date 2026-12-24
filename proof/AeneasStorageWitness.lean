/- Actual Aeneas definitions, with the four standard string primitives as
explicit imports. Pin content, routing, ownership and failure order at the
normalization sites; operational browser effects still need the live witness. -/
import TodoDom
import Lean

open Aeneas Aeneas.Std Result Error ControlFlow TodoMvcModel
namespace StorageWitness
noncomputable section

theorem count : json.escaped_count = ok 34#u32 := by rfl

theorem quoteLoop (text : String) (code : Std.U32) :
    json.encode_text_loop.body text code = (do
      if 0#u32 < code then
        let i ← code - 1#u32
        let slash ← alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr "\\")
        let body ← json.escape_body i
        let escape ← alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add slash body
        let input ← alloc.string.String.as_str text
        let old ← json.escaped_char i
        let replacement ← alloc.string.String.as_str escape
        let output ← TodoMvcModel.alloc.str.Str.replace input old replacement
        ok (cont (output,i))
      else ok (done text)) := by rfl

theorem suffix (rest : Str) (odd : Bool) :
    json.escapes_next_loop.body rest odd = (do
      let parts ← TodoMvcModel.core.str.Str.strip_suffix rest (toStr "\\")
      match parts with
      | none => ok (done odd)
      | some before => ok (cont (before, ¬ odd))) := by rfl

theorem findEscape (value : String) (rest after : Str) (code : Std.U32) :
    json.decode_escapes_loop0_loop0.body value rest after code = (do
      let limit ← json.escaped_count
      if code = limit then ok (done (value, rest, false))
      else
        let suffix ← json.escape_body code
        let part ← TodoMvcModel.core.str.Str.strip_prefix after suffix
        match part with
        | none =>
          let next ← code + 1#u32
          ok (cont next)
        | some next =>
          let character ← json.escaped_char code
          let updated ← alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add value character
          ok (done (updated, next, true))) := by rfl

theorem decodeEscapes (value : String) (rest : Str) :
    json.decode_escapes_loop0.body value rest = (do
      let parts ← TodoMvcModel.core.str.Str.split_once rest (toStr "\\")
      match parts with
      | none =>
        let result ← alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add value rest
        ok (done (some result))
      | some p =>
        let (before, after) := p
        let prefixText ← alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add value before
        let (next, tail, found) ← json.decode_escapes_loop0_loop0 prefixText rest after 0#u32
        if found then ok (cont (next,tail)) else ok (done none)) := by rfl

theorem decodeText (rest : Str) (raw : String) :
    json.decode_text_loop.body rest raw = (do
      let parts ← TodoMvcModel.core.str.Str.split_once rest (toStr "\"")
      match parts with
      | none => ok (done none)
      | some p =>
        let (before, after) := p
        let current ← alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add raw before
        let escaped ← json.escapes_next before
        if escaped then
          let next ← alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add current (toStr "\"")
          ok (cont (after,next))
        else
          let text ← alloc.string.String.as_str current
          let parsed ← json.decode_escapes text
          match parsed with
          | none => ok (done none)
          | some value =>
            let tail ← alloc.string.String.Insts.CoreConvertFromShared0Str.from after
            ok (done (some { value, rest := tail }))) := by rfl

theorem decodeRows (version nextId : Std.U32) (rest : String)
    (tasks : alloc.vec.Vec todo.SavedTask) (more : Bool) :
    json.decode_loop.body version nextId rest tasks more = (do
      if more then
        let text ← alloc.string.String.as_str rest
        let next ← json.decode_task text
        match next with
        | none => ok (done none)
        | some parsed =>
          let rows ← alloc.vec.Vec.push tasks parsed.task
          let tail ← alloc.string.String.as_str parsed.rest
          let separator ← TodoMvcModel.core.str.Str.strip_prefix tail (toStr ",")
          match separator with
          | none =>
            let closing ← TodoMvcModel.core.str.Str.strip_prefix tail (toStr "]")
            match closing with
            | none => ok (done none)
            | some after =>
              let text ← alloc.string.String.Insts.CoreConvertFromShared0Str.from after
              ok (cont (text,rows,false))
          | some after =>
            let text ← alloc.string.String.Insts.CoreConvertFromShared0Str.from after
            ok (cont (text,rows,more))
      else
        let text ← alloc.string.String.as_str rest
        let closing ← TodoMvcModel.core.str.Str.strip_prefix text (toStr "}")
        match closing with
        | none => ok (done none)
        | some after =>
          let complete ← TodoMvcModel.core.str.Str.is_empty after
          if complete then ok (done (some {version, next_id := nextId, tasks}))
          else ok (done none)) := by rfl

end
open Lean Elab Command in
run_cmd do
  let chars := (List.range 32).map (fun n => String.singleton (Char.ofNat n)) ++ ["\"","\\"]
  let escaped := ["u0000","u0001","u0002","u0003","u0004","u0005","u0006","u0007",
    "b","t","n","u000b","f","r","u000e","u000f","u0010","u0011","u0012","u0013",
    "u0014","u0015","u0016","u0017","u0018","u0019","u001a","u001b","u001c","u001d",
    "u001e","u001f","\"","\\"]
  unless chars.length == 34 && escaped.length == chars.length do throwError "escape table"
  (chars.zip escaped).zipIdx.forM fun pair => do
    let code := Syntax.mkNumLit (toString pair.2)
    let number ← `(term| Aeneas.Std.U32.ofNat $code:num (by decide))
    elabCommand (← `(command| example : TodoMvcModel.json.escaped_char $number =
      Aeneas.Std.Result.ok (Aeneas.Std.toStr $(quote pair.1.1)) := by rfl))
    elabCommand (← `(command| example : TodoMvcModel.json.escape_body $number =
      Aeneas.Std.Result.ok (Aeneas.Std.toStr $(quote pair.1.2)) := by rfl))
  IO.println "checked JSON source, loop bodies and 34 escape pairs"
end StorageWitness
