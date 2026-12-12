import JCA.Colouring.SingleData
import JCA.Certificate.Common

namespace JCA.Colouring.Single
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop} {u : Fin n}
    {D C : Constraint rank (Fin n)} {μ β B : Bodies rank n}

/-- Every output may read at most the one input u. In particular
    this allows leading data and any number of trailing inputs. -/
structure Visible (U : Fin n → Prop) (u : Fin n) : Prop where
  input : U u
  unique : ∀ i j, U i → ¬ U j → i < j → i = u

theorem premise (only : InputOnly U D) (scope : Strategy U B) (θ : Val rank n) :
    Holds D (read B θ) ↔ Holds D θ := by
  have same (i : Fin n) (hi : U i) : read B θ i = θ i := by rw [read,scope.1 _ hi,eval]
  exact ⟨input_substitution only same,input_substitution only (fun i hi => (same i hi).symm)⟩

theorem strategy_iff (A : Alphabet rank) (only : InputOnly U D) (mgu : MGU D μ) :
    One U D C ↔ ∃ B : Bodies rank n, Strategy U B ∧ Unifies C (fun i => (B i).sub μ) := by
  rw [one_iff A]
  constructor
  · rintro ⟨B,scope,_,checks⟩
    refine ⟨B,scope,(unifies_map C B μ).mp ((mgu.entails A).mp ?_)⟩
    intro θ sat
    exact (holds_map C B θ).mpr (checks θ ((premise only scope _).mpr sat))
  · rintro ⟨B,scope,unif⟩
    refine ⟨B,scope,⟨_,(premise only scope _).mpr
      (mgu.unifies.instances fun _ => A.base)⟩,?_⟩
    intro θ sat
    exact (holds_map C B θ).mp ((mgu.entails A).mpr ((unifies_map C B μ).mpr unif)
      θ ((premise only scope _).mp sat))

section
variable (U : Fin n → Prop) [DecidablePred U]

/-- Apply the premise MGU only at inputs. Rigid residual names live
    in the right summand, separately from the flexible output names. -/
def encode (μ : Bodies rank n) (i : Fin n) : Pattern rank (Name n) :=
  if U i then (μ i).sub (fun r => hole (.inr r)) else hole (.inl i)

def equations (μ : Bodies rank n) (C : Constraint rank (Fin n)) :=
  C.map (Eqn.map (encode U μ))

theorem factor (scope : Strategy U B)
    (eq : ∀ j, ¬ U j → (B j).sub μ = β j) :
    Unifies C (fun i => (B i).sub μ) ↔
    Unifies (equations U μ C) (Sum.elim β hole) := by
  rw [equations,unifies_map]
  have same : (fun i => (B i).sub μ) = fun i => fill β (encode U μ i) := by
    funext i
    rw [encode]
    split
    · rename_i hi
      rw [scope.1 _ hi,sub,fill,sub_sub]
      exact (sub_id _).symm
    · exact eq _ (by assumption)
  rw [same]
  rfl
end

theorem generated (μ : Bodies rank n) (p : Term rank n)
    (allowed : ∀ i, occurs i p → i = u) : Generated (μ u) (p.sub μ) := by
  induction p with
  | hole i =>
    rw [sub,allowed i rfl]
    exact .copy
  | node g args ih =>
    exact .make g _ fun i => ih i (fun j h => allowed _ ⟨i,h⟩)

variable [DecidablePred U]

theorem to_solution (A : Alphabet rank) (visible : Visible U u)
    (only : InputOnly U D) (mgu : MGU D μ) (answer : One U D C) :
    ∃ β, Solves (μ u) (equations U μ C) β ∧ Data u β := by
  obtain ⟨B,scope,unif⟩ := (strategy_iff A only mgu).mp answer
  let β : Bodies rank n := fun i => if U i then lift A.base else (B i).sub μ
  have eq (j : Fin n) (hj : ¬ U j) : (B j).sub μ = β j := (if_neg hj).symm
  refine ⟨β,⟨?_,(factor U scope eq).mp unif⟩,?_⟩
  · intro j
    by_cases hj : U j
    · rw [show β j = lift A.base from if_pos hj]
      exact ground _ _
    rw [← eq j hj]
    apply generated
    intro i occ
    obtain ⟨hi,lt⟩ := scope.2 j hj i occ
    exact visible.unique _ _ hi hj lt
  · intro j lt
    by_cases hj : U j
    · rw [show β j = lift A.base from if_pos hj]
      exact closed_lift _
    have h : Closed (B j) := by
      intro i occ
      obtain ⟨hi,lt'⟩ := scope.2 j hj i occ
      have := visible.unique _ _ hi hj lt'
      omega
    rw [← eq j hj,closed_sub h]
    exact h

end JCA.Colouring.Single
