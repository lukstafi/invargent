import JCA.PrimeCM.TapeCover
import JCA.PrimeCM.TapeMove

namespace JCA.PrimeCM.Tape
open Turing

variable {Q A : Type} [DecidableEq A]
  (M : Machine Q A) (letters : Binary.Cover A)

theorem forward {x : Window Q A} (h : Window.Finishes M x) :
    (compile M letters).Halts (pack letters x) := by
  induction h with
  | halt e => exact stop M letters e
  | step e _ ih => exact (step M letters e).accept ih

theorem backward {x : Window Q A} (h : (compile M letters).Halts (pack letters x)) :
    Window.Finishes M x := by
  obtain ⟨n,t⟩ := timed h
  clear h
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    cases eq : Window.read M x with
    | none => exact .halt eq
    | some action =>
      obtain ⟨q,b,d⟩ := action
      obtain ⟨m,lt,r⟩ := (step M letters eq).advance t
      exact .step eq (ih m lt r)

/-- The code depends on the machine and its alphabet. The input only
    changes register B. Register A and the scratch register start at zero. -/
theorem reduction (w : List A) : (compile M letters).Halts (enter M letters w) ↔ M.Halts w :=
  Iff.trans ⟨backward M letters,forward M letters⟩ (Window.input_iff M w)

end JCA.PrimeCM.Tape
