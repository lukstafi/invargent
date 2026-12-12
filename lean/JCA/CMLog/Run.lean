import JCA.CMLog.Step
import JCA.Flow.Run
import JCA.Repeated.Literal

namespace JCA.CMLog
open Binary Repeated.Stacks

section
variable {Q A : Type} [DecidableEq Q] [DecidableEq A] (E : Engine Q A) (qs : Cover Q) (as : Cover A)

theorem run (x : Frame Q A) :
    Flow.Run (spec E qs as) (config x) (config E.stop) ↔ E.Runs x := by
  constructor
  · intro h
    generalize a : config x = u at h
    generalize b : config E.stop = v at h
    induction h generalizing x with
    | refl => rw [config_inj (a.trans b.symm)]; exact .done
    | cons t h _ ih =>
      obtain ⟨y,l,r⟩ := step E qs as h
      rw [config_inj (a.trans l)]
      exact .more (ih _ r.symm b)
  · intro h
    induction h with
    | done => exact .refl _
    | more _ ih =>
      obtain ⟨t,h,l,r⟩ := record_step E qs as _
      rw [← l]
      exact .cons t h (r.symm ▸ ih)

end

open Repeated.Interpreter Repeated.CM2

abbrev C := Token PC Symbol
abbrev S := State PC Symbol

def D : TwoRigid.Spec C S := spec E controls symbols
def start (M : Code) (v : Point) : Chains.Data C := config (input M v)
def finish : Chains.Data C := config E.stop

theorem reduction (M : Code) (v : Point) :
    Flow.Run D (start M v) finish ↔ Terminates M v :=
  (run E controls symbols _).trans (simulates M v)

theorem start_inj {M N : Code} {v w : Point} (h : start M v = start N w) :
    M = N ∧ v = w :=
  Prod.mk.inj (Repeated.Universal.input_inj (M,v) (N,w) (congrArg visible (config_inj h)))

end JCA.CMLog
