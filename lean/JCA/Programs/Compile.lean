import JCA.Programs.Declaration

namespace JCA.Programs
open Pattern Branching
variable {S X : Type} {r : S → Nat} {D C : Bool → Constraint r X}

/-- Each row must admit at least one joint premise and conclusion instance.
    The two rows need not have a common instance. -/
def Feasible (D C : Bool → Constraint r X) :=
  ∀ i, ∃ g, Holds (D i) g ∧ Holds (C i) g

theorem feasible_of_answer (h : HasAnswer D C) : Feasible D C := by
  obtain ⟨_,_,a⟩ := h
  intro i
  obtain ⟨⟨g,e,d⟩,rel⟩ := a i
  exact ⟨g,d,rel g e d⟩

/-- Two ordinary unifications per row. -/
structure Prepared (D C : Bool → Constraint r X) where
  xs : Roster X
  premise : ∀ i, Solved (D i)
  body : ∀ i, Solved ((C i).map (Eqn.map (premise i).rhs))

noncomputable def prepare (xs : Roster X) (ok : Feasible D C) : Prepared D C where
  xs := xs
  premise i := Solved.ofHolds (ok i).choose_spec.1
  body i := by
    let U := Solved.ofHolds (ok i).choose_spec.1
    let g := (ok i).choose
    have instanceEq : (fun x => eval (fun y : U.Name => g y.val) (U.rhs x)) = g := by
      funext x
      have eq := U.run.ground (ok i).choose_spec.1 x
      change eval g (U.μ x) = g x at eq
      rw [← U.restore,eval_sub] at eq
      exact eq
    have holds : Holds ((C i).map (Eqn.map U.rhs)) (fun y => g y.val) := by
      rw [holds_map,instanceEq]
      exact (ok i).choose_spec.2
    exact Solved.ofHolds holds

/-- Conditions needed of the declarations, stated over the full type
    signature, including T, E₁, E₂, R and the arrow. -/
structure Compiles (P : Program r X) (D C : Bool → Constraint r X) where
  copy : ∀ i, P.γ i → P.β i
  guard : ∀ i g, Holds (P.embed D i) g ↔ ∃ b, P.introIndices i b = g
  use : ∀ i b, Holds (P.embed C i) (P.introIndices i b) ↔
    ∃ c, P.useIndices i c = b
  residual : ∀ i c y, P.useIndices i c (copy i y) = c y

namespace Prepared

variable (A : Prepared D C)

noncomputable def program : Program r X where
  xs := A.xs
  β i := (A.premise i).Name
  γ i := (A.body i).Name
  beta i := (A.premise i).names A.xs
  gamma i := (A.body i).names ((A.premise i).names A.xs)
  K i := (A.premise i).rhs
  U i := (A.body i).rhs

noncomputable def compiles : Compiles A.program D C where
  copy _ y := y.val
  guard i g := (A.premise i).instances _ A.program.keeps g
  use i b := by
    have eq := (A.body i).instances _ A.program.keeps b
    rw [← Frames.map_translate, holds_map] at eq
    exact eq
  residual i c y := (A.body i).recovered _ c y

end Prepared

theorem Compiles.instantiate {P : Program r X} (a : Compiles P D C) (i : Bool)
    (b : P.β i → P.Ty) (ok : Holds (P.embed C i) (P.introIndices i b)) :
    P.useIndices i (fun y => b (a.copy i y)) = b := by
  obtain ⟨c,rfl⟩ := (a.use _ _).mp ok
  simp only [a.residual]

end JCA.Programs
