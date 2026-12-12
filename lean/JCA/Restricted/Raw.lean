import JCA.Restricted.Residual
import JCA.Restricted.FlatSolver
import JCA.Restricted.Narrow

namespace JCA.Restricted

namespace Tagged
open Programs Binary Binary.Problem

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] [DecidableEq H] (E : R.Index) (l : I → Source L H)
    (A : Wide.Template H I) (t : Raw)

def residual (fits : Wide.Fits R l A t) : Residual (program E A t) where
  arg _
    | .inl x => .inl (.inl x)
    | .inr y => .inr (.inl y)
  field _
    | .inl h => .inl (Fixed.copy h)
    | .inr v => .inr (v,false)
  at_K _ := by rintro (x|v) <;> rfl
  at_U i := by
    rintro (h|v)
    · have pos := fits i (Fixed.copy h)
      have e : Fixed.U R l i (Fixed.copy h) = .hole h := by cases h <;> rfl
      rw [e] at pos
      change U A t i (.inl (Fixed.copy h)) = _
      rw [U]
      cases same : A i (Fixed.copy h) with
      | hole x =>
        rw [same,Pattern.sub] at pos
        cases x with
        | none =>
          unfold Option.elim at pos
          cases val : Signature.ground t
          rw [val,Pattern.lift] at pos
          contradiction
        | some u =>
          have eq := Pattern.hole.inj (show Pattern.hole u = _ from pos)
          subst u
          rfl
      | node s f =>
        rw [same,Pattern.sub] at pos
        contradiction
    · rfl

variable {J C X : Type} [DecidableEq J] [DecidableEq C] [DecidableEq X]
    (M : Chains.System J C X) (x : X)

/-- Height-bounded hardness transfer for the written conjunction
    constraints, with their actual quantifier prefix. -/
theorem raw (w : Chains.Data C) :
    let P := instanceOf M x w
    HasPrefixAnswer P.univ P.premise P.conclusion ↔ ∃ d, M.Solves d ∧ d x = w := by
  let a := residual (Fixed.Pin.E M x) _ _ _ (Wide.fits M x w)
  exact (a.raw alphabet (fun _ _ => False) (fun _ => True)).trans (instance_iff M x w _ _)

end Tagged

namespace Flat
open Programs

variable {S X : Type} {r : S → Nat} {P : Program r X}
  [DecidableEq S] [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

theorem raw (A : Residual P) (syms : Roster S) (flat : Tests P) :
    (solve P syms).isSome = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion :=
  (solve_iff P syms flat (fun _ _ => False) (fun _ => True)).trans (A.raw syms _ _).symm

end Flat
end JCA.Restricted
