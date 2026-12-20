-- Generated from schemas/todo_snapshot.json by tools/gen_todo_snapshot.py.
import BrowserGuards

namespace BrowserBoundary

structure SavedTask where
  id : U32
  completed : Bool
  title : String

def decodeSavedTask : Wire → Option SavedTask
  | .object fields => do
      let id ← fields.lookup "id" >>= decodeU32
      let completed ← fields.lookup "completed" >>= decodeBool
      let title ← fields.lookup "title" >>= decodeText
      return { id, completed, title }
  | _ => none

structure Snapshot where
  version : U32
  nextId : U32
  tasks : List (SavedTask)

def decodeSnapshot : Wire → Option Snapshot
  | .object fields => do
      let version ← fields.lookup "version" >>= decodeU32
      let nextId ← fields.lookup "next_id" >>= decodeU32
      let tasks ← fields.lookup "tasks" >>= (decodeArray decodeSavedTask)
      return { version, nextId, tasks }
  | _ => none

def snapshotContract := "{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}"

def savedTaskGuard := guardFn "savedTask" [
  check [.isRecord ["id", "completed", "title"]] "record",
  .call (.named "u32") ["id"],
  .call (.named "bool") ["completed"],
  .call (.named "text") ["title"]]

def snapshotGuard := guardFn "snapshot" [
  check [.isRecord ["version", "next_id", "tasks"]] "record",
  .call (.named "u32") ["version"],
  .call (.named "u32") ["next_id"],
  .check ["tasks"] [.isArray] "array",
  .each ["tasks"] (.named "savedTask")]

/-- One guard per record, printed by `BrowserBoundary.GuardFn.js`. -/
def recordGuards : Table := entries [savedTaskGuard, snapshotGuard]

end BrowserBoundary
