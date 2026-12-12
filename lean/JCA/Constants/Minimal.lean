import JCA.Constants.Distinct
import JCA.Constants.Steps
import JCA.Decision.Graph

namespace JCA.Constants
open Pattern Colouring

variable {S B : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop}
    (P : Fin n → Pattern rank (Fin n))

def roots := (indices n).filter fun i => self i (P i)

@[simp] theorem mem_roots (i : Fin n) : i ∈ roots P ↔ P i = hole i := by simp [roots]

theorem split_length : n = (roots P).length + (emit P).length := by
  rw [emit_length]
  simpa [List.countP_eq_length_filter,roots,constrained] using
    (List.length_eq_countP_add_countP (fun i => self i (P i)) (l := indices n))

variable (only : ∀ s, rank s = 0) (A : Alphabet rank) (can : Canonical U P)
    {E : Constraint rank (Fin n ⊕ B)}
include only A can

/-- If a unification run forces every equation in the emitted answer,
    it needs at least as many pivots as that answer has equations.
    Each input coordinate is either bound by a pivot or appears as the
    residual variable of one of the answer's roots. -/
theorem pivot_bound {ps} (run : Run E ps) (sub : ∀ g, projects E g → inst P g) :
    (emit P).length ≤ ps.length := by
  classical
  let Q := fun i => compose ps (.inl i)
  have below : Below Q P := by
    apply (below_iff only A can).mpr
    rintro g ⟨ρ,eq⟩
    apply sub
    refine ⟨fun y => eval ρ (compose ps (.inr y)),?_⟩
    apply (run.mgu.instances _).mpr
    refine ⟨ρ,?_⟩
    rintro (i|y)
    · exact eq i
    · rfl
  let input : Fin n → Pattern rank (Fin n ⊕ B) := fun i => hole (.inl i)
  let names := (ps.map fun a => hole a.var) ++ (roots P).map Q
  have cover : ∀ x ∈ List.ofFn input, x ∈ names := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    by_cases mem : Sum.inl i ∈ ps.map Pivot.var
    · obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
      exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,congrArg hole e⟩)
    · have free : Q i = input i := untouched mem
      have hi := below i
      rw [free] at hi
      cases e : P i with
      | node =>
        rw [e,Pattern.sub] at hi
        cases hi
      | hole j =>
        rw [e,Pattern.sub] at hi
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨j,(mem_roots P j).mpr (can.origin _ _ e).2,hi.symm⟩)
  have nodup : (List.ofFn input).Nodup :=
    nodup_ofFn (fun _ _ eq => Sum.inl.inj (hole.inj eq))
  have count := Decision.minimal nodup cover
  simp only [names,List.length_ofFn,List.length_append,List.length_map] at count
  have := split_length P
  omega

/-- No satisfiable presentation can use fewer equations, even if it
    introduces auxiliary variables or describes a smaller relation. -/
theorem emit_minimal {g} (sat : projects E g) (sub : ∀ t, projects E t → inst P t) :
    (emit P).length ≤ E.length := by
  obtain ⟨_,h⟩ := sat
  obtain ⟨_,run,_⟩ := guided E h _ (covered E)
  exact Nat.le_trans (pivot_bound P only A can run sub)
    (Nat.le_trans (steps only run).1 (active_bound _))

theorem minimal_presentation (same : Presents E P) : (emit P).length ≤ E.length :=
  emit_minimal P only A can
    ((same _).mpr ⟨fun _ => A.base,fun _ => rfl⟩) (fun t => (same t).mp)

end JCA.Constants
