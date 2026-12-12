import JCA.Constants.Canonical

namespace JCA.Constants
open Pattern Colouring

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U : Fin n → Prop} (P : Fin n → Pattern rank (Fin n))

def self (x : Fin n) : Pattern rank (Fin n) → Bool
  | .hole y => x == y
  | .node .. => false

@[simp] theorem self_iff (x : Fin n) (p : Pattern rank (Fin n)) :
    self x p ↔ p = .hole x := by cases p <;> simp [self]; exact eq_comm

def constrained := (indices n).filter fun i => !self i (P i)

@[simp] theorem mem_constrained (i) : i ∈ constrained P ↔ P i ≠ .hole i := by
  simp [constrained,← Bool.not_eq_true]

/-- An unconstrained parameter takes its value from the first coordinate
    where it occurs. Every other coordinate needs just one equation. -/
def emit : Constraint rank (Fin n ⊕ Empty) :=
  equations (constrained P) (fun i => (P i).sub (fun x => .hole (.inl x)))

theorem emit_iff (g : Fin n → Tree rank) (b : Empty → Tree rank) :
    Holds (emit P) (Sum.elim g b) ↔ ∀ i, g i = (P i).eval g := by
  simp only [Holds,emit,equations,List.forall_mem_map,mem_constrained,
    eval_sub,eval,Sum.elim_inl]
  constructor
  · intro good i
    by_cases fixed : P i = .hole i
    · rw [fixed]; rfl
    · exact good i fixed
  · exact fun h i _ => h i

theorem emit_exact (only : ∀ s, rank s = 0) (can : Canonical U P) : Presents (emit P) P := by
  intro g
  constructor
  · rintro ⟨b,h⟩
    exact ⟨g,(emit_iff ..).mp h⟩
  · rintro ⟨ρ,eq⟩
    refine ⟨Empty.elim,(emit_iff ..).mpr ?_⟩
    intro i
    cases e : P i with
    | hole x =>
      rw [eval,eq i,eq x,(can.origin _ _ e).2,e]
    | node s args => rw [eq i,e,leaf_eq only,eval_lift,eval_lift]

theorem emit_valid (only : ∀ s, rank s = 0) (base : Tree rank) (can : Canonical U P) :
    Valid U (emit P) := by
  let ρ := fun _ : Fin n => base
  let play := fun g i => eval (assign U P ρ g) (P i)
  refine fun b => ⟨play, legal_assign U P (canonical_fresh only can) ρ, fun g => ?_⟩
  obtain ⟨t,h⟩ := (emit_exact P only can _).mpr ⟨assign U P ρ g,fun _ => rfl⟩
  exact (emit_iff ..).mpr ((emit_iff ..).mp h)

theorem emit_length : (emit P).length = (constrained P).length := List.length_map _

theorem emit_bound [DecidablePred U] (can : Canonical U P) :
    (emit P).length ≤ ((indices n).filter fun i => decide (¬U i)).length := by
  rw [emit_length]
  apply List.Sublist.length_le
  have eq : (constrained P).filter (fun i => decide (¬ U i)) = constrained P :=
    List.filter_eq_self.mpr fun i m =>
      decide_eq_true fun hi => (mem_constrained P i).mp m (can.input i hi)
  rw [← eq]
  exact List.Sublist.filter _ List.filter_sublist

end JCA.Constants
