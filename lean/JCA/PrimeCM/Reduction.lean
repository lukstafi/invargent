import JCA.PrimeCM.Simulation
import JCA.PrimeCM.Assembler

namespace JCA.PrimeCM
open Repeated.CM2

variable {Q : Type} (P : Program Q)

/-- Each source transition consumes a positive number of target
    transitions, so a halting target has a finite source run. -/
theorem halts (u : Q) (x : Counter.Config Q) :
    (compile P u).Halts (encode x) ↔ P.Halts x := by
  constructor
  · intro t
    obtain ⟨k,h⟩ := ((compile P u).halts_iff _).mp t
    clear t
    induction k using Nat.strongRecOn generalizing x with
    | ind k ih =>
      cases e : P.next x with
      | none => exact .done e
      | some y =>
        obtain ⟨w,first,path⟩ := simulate P u e
        cases k with
        | zero => simp [Repeated.Program.stops,first] at h
        | succ k =>
          have tail : (compile P u).stops k w = true := by
            simpa [Repeated.Program.stops,first] using h
          obtain ⟨m,le,run⟩ := path.shorten tail
          exact .more e (ih m (by omega) y run)
  · intro t
    induction t with
    | done no => exact .done (finish P u no)
    | more h _ ih =>
      obtain ⟨w,first,path⟩ := simulate P u h
      exact .more first (path.prepend ih)

variable [DecidableEq Q] (qs : Binary.Cover Q)

def emit (u : Q) : Code := Assembler.compile (compile P u) (states qs)

def enter (x : Counter.Config Q) : Point := Assembler.enter (states qs) (encode x)

theorem reduction (u : Q) (x : Counter.Config Q) :
    Terminates (emit P qs u) (enter qs x) ↔ P.Halts x :=
  (Assembler.reduction _ _ _).trans (halts P u x)

end JCA.PrimeCM
