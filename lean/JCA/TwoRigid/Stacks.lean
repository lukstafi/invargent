import JCA.TwoRigid.Interface
import JCA.StackLog.Rigid

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

namespace Log
open Stacks StackLog
variable {Q A : Type} [DecidableEq A] (M : List (Edge Q A)) (qs : Binary.Cover Q)
    (as : Binary.Cover A) (z : Config Q A)

def spec : Spec (Token M) (Kind M) :=
  ⟨parser M qs as,.accept,image M z⟩

theorem accepted {w} (h : (spec M qs as z).machine.eval w = (spec M qs as z).accept) :
    ∃ t u, w = .fork t u ∧ parse M (.fork t u) = .accept := by
  change (parser M qs as).eval w = .accept at h
  rw [table] at h
  cases w with
  | leaf c => cases c <;> cases h
  | fork t u => exact ⟨t,u,rfl,h⟩

theorem fits (x : Config Q A) :
    (spec M qs as z).Fits (record M x) ↔ Stacks.Run M x z := by
  rw [← valid_iff]
  constructor
  · rintro ⟨w,h,k⟩
    obtain ⟨t,u,rfl,ok⟩ := accepted M qs as z h
    obtain ⟨a,e⟩ := k false
    obtain ⟨b,f⟩ := k true
    have first : read M z false t = .fork (record M x) a ∧ read M z false u = a :=
      Data.fork.inj e
    have last : read M z true t = b ∧ read M z true u = b := Data.fork.inj f
    exact ⟨t,u,ok,by rw [first.1,first.2],last.1.trans last.2.symm⟩
  · rintro ⟨t,u,h,a,b⟩
    refine ⟨.fork t u,(table M qs as _).trans h,fun i => ⟨read M z i u,?_⟩⟩
    change read M z i (.fork t u) = _
    cases i
    · rw [read_fork,a]; rfl
    · rw [read_fork,b]; rfl

end Log

end JCA.TwoRigid
