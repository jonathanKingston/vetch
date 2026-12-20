import Lean.Data.Json

/-!
A model of the scope machinery in `BrowserPlatform.runtime`: `start` and
`stop`, `scope.dispatch` and `drain`, `scopeCall` frames and `put`/`get`
handles, Function handles, and listener and timer bookkeeping.

The application is a script per callback (`App`); each `Act` is one js-dom call
a Rust callback can make. The host is a small DOM: event targets with listener
lists (an add of an equal listener does nothing, and a listener removed during
dispatch is skipped), one-shot timers and fetches the host settles. `tools/browser_runtime_diff.mjs`
runs the real `start` from the generated `dom-checked.mjs`, with the real
generated `dom-idl.mjs`, against a stub DOM with the same rules, and compares
its log and final host state with `runCase` here.
-/

namespace BrowserRuntime

/-- A host object. Elements and events are numbered from one shared counter. -/
inductive Obj where
  | win
  | el (n : Nat)
  | ev (n : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a Function handle: an event callback
    (`fn(&mut state, {raw})`), a timer callback (`fn(&mut state)`) or a
    fetch callback (`fn(&mut state, result)`). -/
inductive CbKind where
  | event
  | timer
  | fetch
  deriving DecidableEq, Repr

/-- A Rust callback: its index and kind. -/
structure Key where
  handler : Nat
  kind : CbKind
  deriving DecidableEq, Repr

/-- One js-dom call. Handles and Function ids are absolute numbers, so a
    script can name a stale or never-issued one. -/
inductive Act where
  /-- `dom_create("div")`: a new element, put as a handle. -/
  | create
  /-- `dom_focus(h)`: fires `focus` at the element synchronously. -/
  | focus (h : Nat)
  /-- `dom_event_function`, `dom_timer_function` or `dom_fetch_function`. -/
  | fn (k : Key)
  /-- `dom_add_event_listener_with_options(h, type, f, capture, 0, 0)`; `h = 0` is `window`. -/
  | listen (h : Nat) (type : String) (f : Nat) (capture : Bool)
  /-- `dom_remove_event_listener_with_options(h, type, f, capture)`. -/
  | unlisten (h : Nat) (type : String) (f : Nat) (capture : Bool)
  /-- `dom_set_timeout(f, 0)` or `dom_request_animation_frame(f)`. -/
  | schedule (f : Nat) (raf : Bool)
  /-- `dom_clear_timeout(t)` or `dom_cancel_animation_frame(t)`. -/
  | cancel (t : Nat) (raf : Bool)
  /-- `dom_fetch_text(url, f)`. -/
  | fetchText (f : Nat)
  /-- The callback panics. -/
  | panic
  /-- `dom_create("div")`, then `dom_focus` on the new handle. -/
  | createFocus
  /-- `dom_create("div")`, then a listener on the new handle. -/
  | createListen (type : String) (f : Nat) (capture : Bool)
  deriving DecidableEq, Repr

structure App where
  mount : List Act
  unmount : List Act
  handlers : List (Key × List Act)

def App.script (app : App) (k : Key) : List Act :=
  ((app.handlers.find? (·.1 == k)).map (·.2)).getD []

inductive Err where
  | typeError
  | range
  | panic
  | budget
  deriving DecidableEq, Repr

/-- A listener on a host target. `serial` tells apart two registrations of
    equal listeners, so one removed during a dispatch is not called. -/
structure Reg where
  serial : Nat
  target : Obj
  type : String
  native : Nat
  capture : Bool
  deriving DecidableEq, Repr

/-- An entry in `scope.listeners`. -/
structure Entry where
  target : Obj
  type : String
  native : Nat
  capture : Bool
  deriving DecidableEq, Repr

def Entry.matches (e : Entry) (r : Reg) : Bool :=
  e.target == r.target && e.type == r.type && e.native == r.native && e.capture == r.capture

/-- A pending host timer: `requestAnimationFrame` or `setTimeout`, its host
    handle and the runtime's native it calls. -/
structure Pending where
  raf : Bool
  handle : Nat
  native : Nat
  deriving DecidableEq, Repr

/-- A pending host fetch: its number (the runtime keys its abort closure in
    `scope.timers` by an object, numbered here) and the native it settles to. -/
structure HostFetch where
  id : Nat
  native : Nat
  deriving DecidableEq, Repr

/-- A queued `scope.dispatch`: the native's Function id, its event, if any,
    and for a fetch callback whether the fetch succeeded. -/
structure Run where
  native : Nat
  event : Option Obj
  result : Option Bool := none
  deriving DecidableEq, Repr

/-- The second argument a callback gets: none for a timer callback,
    `{ raw }` with a handle (0 when no event was passed) for an event
    callback, and `{ ok }` or `{ err }` for a fetch callback. -/
inductive Raw where
  | none
  | handle (n : Nat)
  | result (ok : Bool)
  deriving DecidableEq, Repr

inductive Out where
  | mount
  | unmount
  | run (k : Key) (raw : Raw)
  | val (n : Nat)
  | unit
  | hostError (e : Err)
  deriving DecidableEq, Repr

/-- A `scopeCall` frame. `base` is ghost state: `nextHandle` when the frame began. -/
structure Frame where
  base : Nat
  values : List (Nat × Obj)
  deriving Repr

structure St where
  frame : Option Frame := none
  nextHandle : Nat := 1
  listeners : List Entry := []
  timers : List (Bool × Nat) := []
  functions : List (Nat × Key) := []
  nextFunction : Nat := 1
  pending : List Run := []
  busy : Bool := true
  stopped : Bool := false
  -- The host.
  dom : List Reg := []
  nextSerial : Nat := 0
  hostTimers : List Pending := []
  nextTimer : Nat := 1
  nextObj : Nat := 1
  /-- Pending fetches' keys in `scope.timers`. -/
  fetchKeys : List Nat := []
  hostFetches : List HostFetch := []
  nextFetch : Nat := 1
  budget : Nat := 0
  log : Array Out := #[]
  deriving Repr

abbrev M := EStateM Err St

def emit (o : Out) : M Unit := modify fun s => { s with log := s.log.push o }

def handleLimit : Nat := 4294967295

/-- `put(value)` for a non-null value. -/
def put (o : Obj) : M Nat := do
  let s ← get
  if s.nextHandle > handleLimit then throw .range
  match s.frame with
  | none => throw .typeError
  | some f =>
    modify fun t => { t with nextHandle := s.nextHandle + 1,
                             frame := some { f with values := (s.nextHandle, o) :: f.values } }
    pure s.nextHandle

/-- The `instanceof` checks the scripts can reach. -/
inductive Kind where
  | element
  | event
  deriving DecidableEq

def Kind.has : Kind → Obj → Bool
  | .element, .el _ => true
  | .event, .ev _ => true
  | _, _ => false

/-- `get(id, kind)`. -/
def getHandle (id : Nat) (k : Kind) : M Obj := do
  let s ← get
  match s.frame.bind fun f => f.values.lookup id with
  | some o => if k.has o then pure o else throw .typeError
  | none => throw .typeError

def eventTarget (id : Nat) : M Obj :=
  if id = 0 then pure .win else getHandle id .element

/-- `hostFunction(handler, native)`: one Function id per callback per scope. -/
def hostFunction (k : Key) : M Nat := do
  let s ← get
  if s.frame.isNone then throw .typeError
  match (s.functions.find? (·.2 == k)).map (·.1) with
  | some id => pure id
  | none =>
    let id := s.nextFunction
    if id > handleLimit then throw .range
    modify fun t => { t with nextFunction := id + 1, functions := s.functions ++ [(id, k)] }
    pure id

/-- `callback(id, ...kinds)`: a Function handle of one of `kinds`. -/
def callback (id : Nat) (kinds : List CbKind) : M Nat := do
  let s ← get
  if s.frame.isNone then throw .typeError
  match s.functions.lookup id with
  | some k => if kinds.contains k.kind then pure id else throw .typeError
  | none => throw .typeError

/-- The kinds a listener or a timer accepts. -/
def scheduled : List CbKind := [.event, .timer]

/-- `target.addEventListener(type, native, options)` (no second equal
    listener on the host), then the push onto `scope.listeners`. -/
def addListener (t : Obj) (type : String) (n : Nat) (cap : Bool) : M Unit :=
  modify fun s =>
    let s := { s with listeners := s.listeners ++ [({ target := t, type, native := n, capture := cap } : Entry)] }
    if s.dom.any (fun r => r.target == t && r.type == type && r.native == n && r.capture == cap)
    then s
    else { s with dom := s.dom ++ [({ serial := s.nextSerial, target := t, type, native := n, capture := cap } : Reg)], nextSerial := s.nextSerial + 1 }

/-- `target.removeEventListener(...)` on the host only, as `dispose` does. -/
def hostRemove (t : Obj) (type : String) (n : Nat) (cap : Bool) : M Unit :=
  modify fun s => { s with dom := s.dom.filter fun r => !(⟨t, type, n, cap⟩ : Entry).matches r }

/-- `removeListener`: the host removal, then the filter of `scope.listeners`. -/
def removeListener (t : Obj) (type : String) (n : Nat) (cap : Bool) : M Unit :=
  modify fun s => { s with dom := s.dom.filter (fun r => !(⟨t, type, n, cap⟩ : Entry).matches r),
                           listeners := s.listeners.filter (· != ⟨t, type, n, cap⟩) }

/-- `window[set](...)`, then the key in `scope.timers`. -/
def addTimer (raf : Bool) (n : Nat) : M Nat :=
  modifyGet fun s => (s.nextTimer,
    { s with hostTimers := s.hostTimers ++ [({ raf, handle := s.nextTimer, native := n } : Pending)],
             nextTimer := s.nextTimer + 1, timers := s.timers ++ [(raf, s.nextTimer)] })

/-- `window[clear](handle)` on the host only, as `dispose` does. -/
def hostClear (raf : Bool) (h : Nat) : M Unit :=
  modify fun s => { s with hostTimers := s.hostTimers.filter fun p => !(p.raf == raf && p.handle == h) }

/-- `cancel`, and a fired timer's wrapper: the host timer goes, then its key. -/
def clearTimer (raf : Bool) (h : Nat) : M Unit :=
  modify fun s => { s with hostTimers := s.hostTimers.filter (fun p => !(p.raf == raf && p.handle == h)),
                           timers := s.timers.filter (· != (raf, h)) }

/-- `fetchText`: the abort closure under a fresh key in `scope.timers`, then
    `window.fetch`. -/
def addFetch (n : Nat) : M Unit :=
  modify fun s => { s with hostFetches := s.hostFetches ++ [⟨s.nextFetch, n⟩],
                           fetchKeys := s.fetchKeys ++ [s.nextFetch], nextFetch := s.nextFetch + 1 }

/-- `controller.abort()`, as `dispose` does: the host drops the request. -/
def hostAbort (id : Nat) : M Unit :=
  modify fun s => { s with hostFetches := s.hostFetches.filter (·.id != id) }

/-- The host settles a fetch, then the runtime's `settle` deletes its key and
    says whether the key was still there. -/
def settleFetch (id : Nat) : M Bool :=
  modifyGet fun s => (s.fetchKeys.contains id,
    { s with hostFetches := s.hostFetches.filter (·.id != id),
             fetchKeys := s.fetchKeys.filter (· != id) })

/-- `scope.dispatch(run, event)` from inside a callback: never drains, since
    every callback runs with `busy` or `stopped` set. -/
def dispatchQueued (r : Run) : M Unit :=
  modify fun s => if s.stopped then s else { s with pending := s.pending ++ [r] }

/-- The regs a dispatch of `type` at `t` calls, captures first. -/
def targetRegs (dom : List Reg) (t : Obj) (type : String) : List Reg :=
  let here := dom.filter fun r => r.target == t && r.type == type
  here.filter (·.capture) ++ here.filter (!·.capture)

def freshEvent : M Obj := modifyGet fun s => (.ev s.nextObj, { s with nextObj := s.nextObj + 1 })

/-- What a native does with an event: a timer native drops it. -/
def nativeRun (s : St) (n : Nat) (event : Option Obj) : Run :=
  match s.functions.lookup n with
  | some k => if k.kind == .timer then ⟨n, none, none⟩ else ⟨n, event, none⟩
  | none => ⟨n, event, none⟩

/-- `focus` fired from inside a callback: each still-registered native queues. -/
def fireQueued (t : Obj) (type : String) : M Unit := do
  let ev ← freshEvent
  (targetRegs (← get).dom t type).forM fun r => do
    let s ← get
    if s.dom.contains r then dispatchQueued (nativeRun s r.native (some ev))

def create : M Nat := do
  let o : Obj := .el (← get).nextObj
  modify fun s => { s with nextObj := s.nextObj + 1 }
  let h ← put o
  emit (.val h)
  pure h

def focus (h : Nat) : M Unit := do
  let o ← getHandle h .element
  fireQueued o "focus"
  emit .unit

def listen (h : Nat) (type : String) (f : Nat) (cap : Bool) : M Unit := do
  let t ← eventTarget h
  let n ← callback f scheduled
  addListener t type n cap
  emit .unit

def execAct : Act → M Unit
  | .create => do let _ ← create
  | .focus h => focus h
  | .createFocus => do focus (← create)
  | .createListen type f cap => do listen (← create) type f cap
  | .fn k => do emit (.val (← hostFunction k))
  | .listen h type f cap => listen h type f cap
  | .unlisten h type f cap => do
    let t ← eventTarget h
    let n ← callback f scheduled
    removeListener t type n cap
    emit .unit
  | .schedule f raf => do
    let n ← callback f scheduled
    emit (.val (← addTimer raf n))
  | .cancel h raf => do
    clearTimer raf h
    emit .unit
  | .fetchText f => do
    let n ← callback f [.fetch]
    addFetch n
    emit .unit
  | .panic => throw .panic

def execScript (acts : List Act) : M Unit := acts.forM execAct

/-- `try body finally cleanup`. -/
def tryFinally' (body : M α) (cleanup : M Unit) : M α :=
  tryCatch (do let a ← body; cleanup; pure a) (fun e => do cleanup; throw e)

/-- `scopeCall(scope, callback, event)` around `body`, which gets the event handle. -/
def scopeCall (event : Option Obj) (body : Option Nat → M Unit) : M Unit := do
  let prev := (← get).frame
  modify fun s => { s with frame := some ⟨s.nextHandle, []⟩ }
  tryFinally' (do
      let h ← match event with
        | some o => some <$> put o
        | none => pure none
      body h)
    (modify fun s => { s with frame := prev })

/-- The harness's budget on callback runs, so a callback loop ends. -/
def spend : M Unit := do
  let s ← get
  if s.budget = 0 then throw .budget
  modify fun t => { t with budget := s.budget - 1 }

def runQueued (app : App) (r : Run) : M Unit :=
  scopeCall r.event fun h => do
    let s ← get
    match s.functions.lookup r.native with
    | none => throw .typeError
    | some k =>
      spend
      emit (.run k (match k.kind, r.result with
        | .event, _ => .handle (h.getD 0)
        | .fetch, some ok => .result ok
        | _, _ => .none))
      execScript (app.script k)

/-- The `while (pending.length)` loop; `fuel` exceeds the budget. -/
def drainLoop (app : App) : Nat → M Unit
  | 0 => pure ()
  | fuel + 1 => do
    match (← get).pending with
    | [] => pure ()
    | r :: rest =>
      modify fun s => { s with pending := rest }
      runQueued app r
      drainLoop app fuel

def drain (app : App) : M Unit := do
  if (← get).busy then return
  modify fun s => { s with busy := true }
  tryFinally' (do drainLoop app ((← get).budget + 1))
    (modify fun s => { s with pending := [], busy := false })

/-- `scope.dispatch` from the host, outside any callback. -/
def dispatch (app : App) (r : Run) : M Unit := do
  if (← get).stopped then return
  modify fun s => { s with pending := s.pending ++ [r] }
  drain app

/-- The browser calls a native; an exception is reported, not propagated. -/
def report (m : M Unit) : M Unit := tryCatch m fun e => emit (.hostError e)

def dispose : M Unit := do
  (← get).listeners.forM fun e => hostRemove e.target e.type e.native e.capture
  modify fun s => { s with listeners := [] }
  (← get).timers.forM fun k => hostClear k.1 k.2
  modify fun s => { s with timers := [] }
  (← get).fetchKeys.forM hostAbort
  modify fun s => { s with fetchKeys := [] }

def start (app : App) : M Unit :=
  tryCatch (do
      scopeCall none fun _ => do emit .mount; execScript app.mount
      modify fun s => { s with busy := false }
      drain app)
    (fun e => do
      modify fun s => { s with stopped := true }
      dispose
      throw e)

def stop (app : App) : M Unit := do
  if (← get).stopped then return
  modify fun s => { s with stopped := true }
  tryFinally' (scopeCall none fun _ => do emit .unmount; execScript app.unmount) dispose

/-- Something the host does between callbacks. -/
inductive Step where
  /-- Dispatch an event of `type` at `window` (0) or element `n`. -/
  | event (target : Nat) (type : String)
  /-- Fire the `i`-th pending timer, if there is one. -/
  | timer (i : Nat)
  /-- Settle the `i`-th pending fetch, if there is one, with a body or a network error. -/
  | settle (i : Nat) (ok : Bool)
  | stop
  deriving Repr

def hostEvent (app : App) (t : Obj) (type : String) : M Unit := do
  let ev ← freshEvent
  (targetRegs (← get).dom t type).forM fun r => do
    let s ← get
    if s.dom.contains r then report (dispatch app (nativeRun s r.native (some ev)))

def hostTimer (app : App) (i : Nat) : M Unit := do
  let s ← get
  match s.hostTimers[i]? with
  | none => pure ()
  | some p =>
    clearTimer p.raf p.handle
    report (dispatch app (nativeRun (← get) p.native none))

/-- The host settles a fetch; `settle` runs the native only if the key was
    still there. A panic in the callback rejects a promise nobody handles,
    which the browser reports. -/
def hostSettle (app : App) (i : Nat) (ok : Bool) : M Unit := do
  let s ← get
  match s.hostFetches[i]? with
  | none => pure ()
  | some f =>
    if ← settleFetch f.id then report (dispatch app ⟨f.native, none, some ok⟩)

def step (app : App) : Step → M Unit
  | .event 0 type => hostEvent app .win type
  | .event (n + 1) type => hostEvent app (.el (n + 1)) type
  | .timer i => hostTimer app i
  | .settle i ok => hostSettle app i ok
  | .stop => report (stop app)

def runAll (app : App) (steps : List Step) : M Unit := do
  report (start app)
  steps.forM (step app)

def runCase (app : App) (steps : List Step) (budget : Nat) : St :=
  match (runAll app steps).run { budget } with
  | .ok _ s => s
  | .error _ s => s

/-! ## JSON driver -/

section
open Lean

def Obj.toJson : Obj → Json
  | .win => "window"
  | .el n => s!"el{n}"
  | .ev n => s!"ev{n}"

def Err.name : Err → String
  | .typeError => "TypeError"
  | .range => "RangeError"
  | .panic => "panic"
  | .budget => "budget"

def CbKind.name : CbKind → String
  | .event => "event"
  | .timer => "timer"
  | .fetch => "fetch"

def Key.toJson (k : Key) : Json := Json.arr #[k.handler, k.kind.name]

def Out.toJson : Out → Json
  | .mount => Json.arr #["mount"]
  | .unmount => Json.arr #["unmount"]
  | .run k .none => Json.arr #["run", k.toJson]
  | .run k (.handle n) => Json.arr #["run", k.toJson, n]
  | .run k (.result true) => Json.arr #["run", k.toJson, Json.mkObj [("ok", "body")]]
  | .run k (.result false) => Json.arr #["run", k.toJson, Json.mkObj [("err", "TypeError")]]
  | .val n => Json.arr #["val", n]
  | .unit => Json.arr #["unit"]
  | .hostError e => Json.arr #["error", e.name]

def keyOf (j : Json) : Except String Key := do
  let h ← (← j.getArrVal? 0).getNat?
  match ← (← j.getArrVal? 1).getStr? with
  | "event" => pure ⟨h, .event⟩
  | "timer" => pure ⟨h, .timer⟩
  | "fetch" => pure ⟨h, .fetch⟩
  | k => throw s!"unknown callback kind {k}"

def actOf (j : Json) : Except String Act := do
  let tag ← (← j.getArrVal? 0).getStr?
  let nat (i : Nat) : Except String Nat := do (← j.getArrVal? i).getNat?
  let str (i : Nat) : Except String String := do (← j.getArrVal? i).getStr?
  let bool (i : Nat) : Except String Bool := do (← j.getArrVal? i).getBool?
  match tag with
  | "create" => pure .create
  | "focus" => pure (.focus (← nat 1))
  | "fn" => pure (.fn (← keyOf (← j.getArrVal? 1)))
  | "listen" => pure (.listen (← nat 1) (← str 2) (← nat 3) (← bool 4))
  | "unlisten" => pure (.unlisten (← nat 1) (← str 2) (← nat 3) (← bool 4))
  | "schedule" => pure (.schedule (← nat 1) (← bool 2))
  | "cancel" => pure (.cancel (← nat 1) (← bool 2))
  | "panic" => pure .panic
  | "fetchText" => pure (.fetchText (← nat 1))
  | "createFocus" => pure .createFocus
  | "createListen" => pure (.createListen (← str 1) (← nat 2) (← bool 3))
  | _ => throw s!"unknown act {tag}"

def scriptOf (j : Json) : Except String (List Act) := do
  (← j.getArr?).toList.mapM actOf

def stepOf (j : Json) : Except String Step := do
  match ← (← j.getArrVal? 0).getStr? with
  | "event" => pure (.event (← (← j.getArrVal? 1).getNat?) (← (← j.getArrVal? 2).getStr?))
  | "timer" => pure (.timer (← (← j.getArrVal? 1).getNat?))
  | "settle" => pure (.settle (← (← j.getArrVal? 1).getNat?) (← (← j.getArrVal? 2).getBool?))
  | "stop" => pure .stop
  | tag => throw s!"unknown step {tag}"

def caseOf (j : Json) : Except String (App × List Step × Nat) := do
  let mount ← scriptOf (← j.getObjVal? "mount")
  let unmount ← scriptOf (← j.getObjVal? "unmount")
  let handlers ← (← (← j.getObjVal? "handlers").getArr?).toList.mapM fun h => do
    pure ((← keyOf (← h.getArrVal? 0)), (← scriptOf (← h.getArrVal? 1)))
  let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM stepOf
  let budget ← (← j.getObjVal? "budget").getNat?
  pure (⟨mount, unmount, handlers⟩, steps, budget)

def resultJson (s : St) : Json :=
  Json.mkObj [
    ("log", Json.arr (s.log.map Out.toJson)),
    ("listeners", Json.arr (s.dom.toArray.map fun r =>
      Json.arr #[r.target.toJson, r.type, r.capture])),
    ("timers", Json.arr (s.hostTimers.toArray.map fun p => Json.arr #[p.raf, p.handle])),
    ("fetches", Json.arr (s.hostFetches.toArray.map fun f => (f.id : Json)))]

def runJson (line : String) : Json :=
  match Json.parse line >>= caseOf with
  | .ok (app, steps, budget) => resultJson (runCase app steps budget)
  | .error e => Json.mkObj [("error", e)]

end

end BrowserRuntime

/-- Reads one JSON case per line and prints `runCase`'s log and host state. -/
partial def runtimeLoop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (BrowserRuntime.runJson line).compress
  stdout.flush
  runtimeLoop stdin stdout

def main : IO Unit := do
  runtimeLoop (← IO.getStdin) (← IO.getStdout)
