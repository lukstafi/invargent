import JCA.LowerRun.Bridge

namespace JCA.LowerRun.Controls
open Words

def rank : Option Bool → Nat
  | none => 0
  | some _ => 1

def left : Letter rank := ⟨some false,rfl⟩
def right : Letter rank := ⟨some true,rfl⟩
def sig : Signature rank := ⟨none,rfl,left⟩
def alphabet := [none,some false,some true]

theorem mono (x) : rank x ≤ 1 := by cases x <;> simp [rank]

theorem cover (x) : x ∈ alphabet := by
  cases x with
  | none => simp [alphabet]
  | some b => cases b <;> simp [alphabet]

/-- The second equation either repeats the first, or swaps its two
    letters. Both equations share the same word variable. -/
def input (same : Bool) : System (Letter rank) (Fin 1) :=
  [([.inr 0],[.inl left,.inl right]),
    ([.inr 0],if same then [.inl left,.inl right] else [.inl right,.inl left])]

def numbered (same : Bool) := fast sig (input same)
def searched (same : Bool) := run sig (input same)

theorem source (same) : Solvable (input same) ↔ same = true := by
  cases same with
  | true =>
    exact ⟨fun _ => rfl,fun _ => ⟨fun _ => [left,right],by simp [Satisfies,input]⟩⟩
  | false =>
    simp [Solvable,Satisfies,input]
    intro σ eq
    rw [eq]
    decide

theorem numbered_iff (same) :
    HasAnswer (numbered same).result.D (numbered same).result.C ↔ same = true :=
  (measured_fast sig mono alphabet _).1.trans (source same)

theorem searched_iff (same) :
    HasAnswer (searched same).result.D (searched same).result.C ↔ same = true :=
  (measured sig mono alphabet _).1.trans (source same)

theorem restored_iff (same) :
    Solvable (back mono alphabet (numbered same).result left right) ↔ same = true :=
  (roundtrip sig mono alphabet left right cover (by decide) _).trans (source same)

set_option maxRecDepth 4096

example : (numbered true).result.n = 58 := by decide
example : (numbered true).result.rows.size = 84 := by decide
example : (numbered true).ticks = 6923 := by decide

example : (searched false).result.n = 94 := by decide
example : (searched false).result.rows.size = 129 := by decide
example : (searched false).ticks = 11518 := by decide

example : (fast sig ([] : System _ (Fin 0))).ticks = 571 := by decide
example : (run sig ([] : System _ (Fin 0))).ticks = 572 := by decide

end JCA.LowerRun.Controls
