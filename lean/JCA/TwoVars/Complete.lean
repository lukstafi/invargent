import JCA.TwoVars.Trace
import JCA.TwoVars.Parser

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

open Stacks StackLog
variable {Q A : Type} (M : List (Edge Q A)) (z : Config Q A)
    (P : Spec (Ink M) S) (hv : P.view = view M z)

include hv

variable [DecidableEq A]

theorem realize {x : Config Q A} (h : Stacks.Run M x z) (i : Hue) :
    ∃ s u, Tape M i s ∧ Picks P s (.fork (paint M i (record M x)) u) ∧ Picks P s u := by
  induction h generalizing i P with
  | refl =>
    have l := Picks.leaf (P := P) false (.inr i)
    have r := Picks.leaf (P := P) true (.inr i)
    rw [hv] at l r
    exact ⟨_,_,.stop i,l,r⟩
  | @cons x y z h _ ih =>
    obtain ⟨r,k,l,f⟩ := emit_step M z h
    obtain ⟨s,u,tape,a,b⟩ := ih P hv (next i)
    have src := choose M z P hv false i r
    have dst := choose M z P hv true i r
    rw [l] at src
    rw [f] at dst
    exact ⟨_,_,.cell i r k tape,.fork src a,.fork dst b⟩

omit hv [DecidableEq A] in
def Aligned (P : Spec C S) (x : Data C) :=
  ∃ t u, P.machine.eval t = P.accept ∧ Picks P t (.fork x u) ∧ Picks P t u

omit hv
variable (qs : Binary.Cover Q) (as : Binary.Cover A)

def spec : Spec (Ink M) (Tag M) := ⟨Recognizer M qs as,.tape 0,view M z⟩

theorem aligned (x : Config Q A) :
    Aligned (spec M z qs as) (paint M 0 (record M x)) ↔ Stacks.Run M x z := by
  constructor
  · rintro ⟨t,u,h,l,r⟩
    exact trace M z (spec M z qs as) rfl ((recognize M qs as t 0).mp h) l r
  · intro h
    obtain ⟨s,u,t,a,b⟩ := realize M z (spec M z qs as) rfl h 0
    exact ⟨_,_,(recognize M qs as s 0).mpr t,a,b⟩

end JCA.TwoVars
