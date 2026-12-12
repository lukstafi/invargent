import JCA.Stacks.Path

namespace JCA.Stacks.Replay
open Counter

def move : Move → Nat → Option Nat
  | .stay, n => some n
  | .inc, n => some (n+1)
  | .dec, n+1 => some n
  | .zero, 0 => some 0
  | _, _ => none

theorem moved (op : Move) (n m : Nat) : move op n = some m ↔ op.Step n m := by
  cases op <;> cases n <;> simp [move,Move.Step] <;> omega

variable {S : Type} [DecidableEq S]

def instruction (e : Counter.Edge S) (x : Counter.Config S) : Option (Counter.Config S) := do
  if x.state = e.src then
    return ⟨e.tgt,← move e.a x.a,← move e.b x.b,← move e.c x.c⟩
  else none

theorem executed (e : Counter.Edge S) (x y : Counter.Config S) :
    instruction e x = some y ↔ e.Step x y := by
  obtain ⟨q,u,v,w⟩ := y
  simp [instruction,Option.bind_eq_some,Counter.Edge.Step,← moved]
  intro _
  constructor
  · rintro ⟨_,a,_,b,_,t,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,a,b,t⟩
  · rintro ⟨rfl,a,b,t⟩
    exact ⟨u,a,v,b,w,t,rfl,rfl,rfl,rfl⟩

variable (M : List (Counter.Edge S))

def replay : Counter.Config S → List Nat → Option (Counter.Config S)
  | x, [] => some x
  | x, i::is => do
    let e ← M[i]?
    let y ← instruction e x
    replay y is

theorem sound {s x y} (h : replay M x s = some y) :
    Path (Counter.Step M) s.length x y := by
  induction s generalizing x with
  | nil =>
    obtain rfl : x = y := Option.some.inj h
    exact .refl _
  | cons i is ih =>
    simp [replay,Option.bind_eq_some,executed] at h
    obtain ⟨e,m,z,p,tail⟩ := h
    exact .cons ⟨e,List.mem_of_getElem? m,p⟩ (ih tail)

theorem complete {n x y} (h : Path (Counter.Step M) n x y) :
    ∃ s, s.length = n ∧ replay M x s = some y := by
  induction h with
  | refl x => exact ⟨[],rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨e,mem,step⟩ := h
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨s,rfl,done⟩ := ih
    refine ⟨i::s,rfl,?_⟩
    simp [replay,get,(executed ..).mpr step,done]

end JCA.Stacks.Replay
