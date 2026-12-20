import LiveWordFields

/- Model the effect order after successful boundary validation. The caller
   supplies the original receiver. The extracted value equation only implies
   the same final record under the stable, non-throwing hypotheses below. -/
namespace LiveRecordUpdates
open LiveWordFields

variable {S E H : Type}

-- Parameterize the order by the actual loan witness. Exchanging x and y
-- has the same pure result in either order, but can fail at different stores.
def exchange (first second : Action S E UInt32)
    (putFirst putSecond : UInt32 → Action S E Unit) : Action S E Unit :=
  bind first fun x => bind second fun y =>
    bind (putFirst y) fun _ => putSecond x

theorem stable_exchange (x y : UInt32) :
    exchange (E := E) (S := UInt32 × UInt32)
      (fun s => (s, .ok s.1)) (fun s => (s, .ok s.2))
      (fun v s => ((v, s.2), .ok ())) (fun v s => ((s.1, v), .ok ()))
      (x, y) = ((y, x), .ok ()) := rfl

theorem exchange_second_read_failed (first second : Action S E UInt32)
    (putFirst putSecond : UInt32 → Action S E Unit) (x : UInt32)
    (s t u : S) (e : E) (h : first s = (t, .ok x)) (k : second t = (u, .error e)) :
    exchange first second putFirst putSecond s = (u, .error e) := by
  simp [exchange, LiveWordFields.bind, h, k]

theorem exchange_after_store (first second : Action S E UInt32)
    (putFirst putSecond : UInt32 → Action S E Unit)
    (x y : UInt32) (s t u v : S) (h : first s = (t, .ok x))
    (k : second t = (u, .ok y)) (m : putFirst y u = (v, .ok ())) :
    exchange first second putFirst putSecond s = putSecond x v := by
  simp [exchange, LiveWordFields.bind, h, k, m]

theorem stable_toggle (b : Bool) :
    bind (S := Bool) (E := E) (fun s => (s, .ok s))
      (fun x _ => (!x, .ok ())) b = (!b, .ok ()) := rfl

theorem copy_observation (read : Action S E UInt32) (put : UInt32 → Action S E Unit)
    (s t : S) (x : UInt32) (h : read s = (t, .ok x)) :
    bind read put s = put x t := by
  simp [LiveWordFields.bind, h]

#print axioms stable_exchange
#print axioms exchange_after_store
#print axioms stable_toggle

def copyThenSet (read : Action S E UInt32) (first second : UInt32 → Action S E Unit)
    (value : UInt32) : Action S E Unit :=
  bind read fun saved => bind (first saved) fun _ => second value

-- Orient the pair as (copy destination, replaced field) in either layout.
theorem stable_pair (v oldDst oldSrc : UInt32) :
    copyThenSet (E := E) (S := UInt32 × UInt32)
      (fun s => (s, .ok s.2))
      (fun x s => ((x, s.2), .ok ()))
      (fun y s => ((s.1, y), .ok ())) v (oldDst, oldSrc) =
        ((oldSrc, v), .ok ()) := by rfl

theorem first_failure (read : Action S E UInt32) (first second : UInt32 → Action S E Unit)
    (v captured : UInt32) (s observed written : S) (e : E)
    (h : read s = (observed, .ok captured)) (k : first captured observed = (written, .error e)) :
    copyThenSet read first second v s = (written, .error e) := by
  simp [copyThenSet, LiveWordFields.bind, h, k]

-- The second store observes even reentrant changes made by the first.
theorem after_first (read : Action S E UInt32) (first second : UInt32 → Action S E Unit)
    (v captured : UInt32) (s observed written : S)
    (h : read s = (observed, .ok captured)) (k : first captured observed = (written, .ok ())) :
    copyThenSet read first second v s = second v written := by
  simp [copyThenSet, LiveWordFields.bind, h, k]

def descend (capture : H → Nat → Action S E H) (store : H → Action S E Unit) :
    List Nat → H → Action S E Unit
  | [], receiver => store receiver
  | i :: path, receiver => bind (capture receiver i) (descend capture store path)

theorem capture_failure (capture : H → Nat → Action S E H) (store : H → Action S E Unit)
    (receiver : H) (i : Nat) (path : List Nat) (s after : S) (e : E)
    (h : capture receiver i s = (after, .error e)) :
    descend capture store (i :: path) receiver s = (after, .error e) := by
  simp [descend, LiveWordFields.bind, h]

theorem stable_path (child : H → Nat → H) (store : H → Action S E Unit)
    (path : List Nat) (receiver : H) (s : S) :
    descend (fun h i state => (state, .ok (child h i))) store path receiver s =
      store (path.foldl child receiver) s := by
  induction path generalizing receiver with
  | nil => rfl
  | cons i path ih => simp [descend, LiveWordFields.bind, ih]

-- A single replacement has no child capture. In particular, a setter
-- which commits a change and then throws leaves that change visible.
theorem direct_outcome (capture : H → Nat → Action S E H)
    (write : H → Int32 → Action S E Unit) (receiver : H) (v : Int32) (s : S) :
    descend capture (fun h => write h v) [] receiver s = write receiver v s := by rfl

theorem stable_signed_store (x v : Int32) :
    descend (S := Int32) (E := E) (H := Unit)
      (fun _ _ s => (s, .ok ())) (fun _ _ => (v, .ok ())) [] () x = (v, .ok ()) := by rfl

-- The return place is local and writing () is silent. Keep the retire
-- action explicit so the two post-write schedules agree even if it fails.
def returnUnit : Action S E Unit := fun s => (s, .ok ())

def replacement (statement : Bool) (copy : Action S E String)
    (write : String → Action S E Unit) (retire : Action S E Unit) : Action S E Unit :=
  LiveWordFields.bind copy fun v =>
    LiveWordFields.bind (write v) fun _ =>
      if statement then LiveWordFields.bind retire fun _ => returnUnit
      else LiveWordFields.bind returnUnit fun _ => retire

theorem cleanup_position (copy : Action S E String) (write : String → Action S E Unit)
    (retire : Action S E Unit) :
    replacement true copy write retire = replacement false copy write retire := by
  have done : LiveWordFields.bind retire (fun _ => returnUnit) = retire := by
    funext s
    unfold LiveWordFields.bind
    cases retire s with
    | mk state result =>
      cases result with
      | error _ => rfl
      | ok value => cases value; rfl
  simp [replacement, done]
  rfl

theorem failed_text_setter (statement : Bool) (copy : Action S E String)
    (write : String → Action S E Unit) (retire : Action S E Unit)
    (s prepared changed : S) (v : String) (e : E)
    (a : copy s = (prepared, .ok v)) (b : write v prepared = (changed, .error e)) :
    replacement statement copy write retire s = (changed, .error e) := by
  simp [replacement, LiveWordFields.bind, a, b]

-- Copy and reset also applies to two distinct mutable inputs. When the
-- JS caller aliases them, both setters act on the same live object.
theorem same_receiver (initial v : UInt32) :
    let set : UInt32 → Action UInt32 E Unit := fun n _ => (n, .ok ())
    copyThenSet (fun s => (s, .ok s)) set set v initial = (v, .ok ()) := by rfl

def increment (read : Action S E UInt32) (write : UInt32 → Action S E Unit)
    (panic : E) (amount : UInt32) : Action S E Unit :=
  bind read fun x => bind (checkedAdd panic x amount) write

def twice (read : Action S E UInt32) (write : UInt32 → Action S E Unit)
    (panic : E) (a b : UInt32) : Action S E UInt32 :=
  bind (increment read write panic a) fun _ =>
    bind (increment read write panic b) fun _ => read

theorem stable_twice (x a b : UInt32) (panic : E)
    (ha : x.toNat + a.toNat < 2^32)
    (hb : (x+a).toNat + b.toNat < 2^32) :
    twice (S := UInt32) (fun s => (s, .ok s)) (fun n _ => (n, .ok ())) panic a b x =
      (x+a+b, .ok (x+a+b)) := by
  simp only [twice, increment, LiveWordFields.bind, checkedAdd, ite_eq_left ha, ite_eq_left hb]

theorem next_read_overflows (read : Action S E UInt32) (write : UInt32 → Action S E Unit)
    (panic : E) (a b x : UInt32) (start written observed : S)
    (first : increment read write panic a start = (written, .ok ()))
    (second : read written = (observed, .ok x))
    (over : 2^32 ≤ x.toNat + b.toNat) :
    twice read write panic a b start = (observed, .error panic) := by
  unfold twice
  simp only [LiveWordFields.bind, first]
  simp [increment, LiveWordFields.bind, second, checkedAdd, Nat.not_lt.mpr over]

theorem return_after_writes (read : Action S E UInt32) (write : UInt32 → Action S E Unit)
    (panic : E) (a b : UInt32) (start middle final : S)
    (first : increment read write panic a start = (middle, .ok ()))
    (second : increment read write panic b middle = (final, .ok ())) :
    twice read write panic a b start = read final := by
  simp [twice, LiveWordFields.bind, first, second]

#print axioms same_receiver
#print axioms stable_twice
#print axioms next_read_overflows
#print axioms return_after_writes
#print axioms cleanup_position
#print axioms failed_text_setter
#print axioms direct_outcome
#print axioms stable_signed_store
#print axioms stable_pair
#print axioms first_failure
#print axioms after_first
#print axioms capture_failure
#print axioms stable_path
end LiveRecordUpdates
