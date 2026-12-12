import JCA.Designated.Escape

namespace JCA.Designated
open Pattern Certificate

variable {S H B : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n) (P : Fin n → Pattern rank H)

/-- After T moves to the end, only earlier retained coordinates can
    block a universal residual. Ordinary projection still keeps T. -/
def Fresh :=
  ∀ i, retained U T i → ∃ p, P i = hole p ∧
    ∀ j, j < i → ¬ T j → ¬ occurs p (P j)

def present := graph (names n) P

theorem projects_present : projects (present P) = inst P :=
  (graph_presents mem_names P).eq

def solved : Var n H → Pattern rank (Var n H)
  | .inl i => (P i).sub (fun p => hole (.inr p))
  | .inr p => hole (.inr p)

theorem trivial_private (σ : Var n H → Pattern rank (Var n B)) (i : Fin n) :
    (solved P (.inl i)).sub σ = (P i).sub (fun p => σ (.inr p)) := by
  rw [solved,sub_sub]
  rfl

theorem solved_mgu : MGU (present P) (solved P) := by
  constructor
  · intro e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact (trivial_private P (solved P) i).symm
  · intro Y σ h
    rintro (i|p)
    · have eq := h _ (List.mem_map.mpr ⟨i,mem_names _,rfl⟩)
      exact eq.symm
    · rfl

theorem uses_solved (i) (p : H) : occurs (.inr p) (solved P (.inl i)) ↔ occurs p (P i) := by
  rw [solved,occurs_sub]
  constructor
  · rintro ⟨q,h,eq⟩
    cases (show Sum.inr p = (Sum.inr q : Var n H) from eq)
    exact h
  · exact fun h => ⟨p,h,rfl⟩

theorem copy_solved (i) (p : H) : solved P (.inl i) = hole (.inr p) ↔ P i = hole p := by
  rw [solved]
  cases P i <;> simp [sub]

theorem scope_iff : (trailing U T).Scope (solved P) ↔ Fresh U T P := by
  constructor
  · intro h i hi
    obtain ⟨p,holeP,uniq,seen⟩ := h (.inl i) hi
    cases p with
    | inl j =>
      rw [solved] at holeP
      cases eq : P i <;> simp [eq,sub] at holeP
    | inr p =>
      refine ⟨p,(copy_solved P i p).mp holeP,?_⟩
      intro j lt keep occ
      by_cases src : retained U T j
      · obtain ⟨q,hq,_,_⟩ := h (.inl j) src
        have o := (uses_solved P j p).mpr occ
        rw [hq] at o
        cases uniq (.inl j) src (hq.trans (congrArg hole (Eq.symm o)))
        exact Nat.lt_irrefl _ lt
      · have need : T j ∨ i < j := seen (.inl j) src ((uses_solved P j p).mpr occ)
        exact need.elim keep (fun gt => by omega)
  · rintro h (i|p) hi
    · obtain ⟨q,eq,early⟩ := h i hi
      refine ⟨.inr q,(copy_solved P i q).mpr eq,?_,?_⟩
      · rintro (j|x) hj e
        · obtain ⟨z,ez,before⟩ := h j hj
          have same := (copy_solved P j q).mp e
          cases hole.inj (ez.symm.trans same)
          rcases (show i < j ∨ i = j ∨ j < i by omega) with lt | rfl | gt
          · exact (before i lt hi.2 (by rw [eq]; rfl)).elim
          · rfl
          · exact (early j gt hj.2 (by rw [ez]; rfl)).elim
        · exact False.elim hj
      · rintro (j|x) hj occ
        · change T j ∨ i < j
          by_cases move : T j
          · exact .inl move
          · have ne : j ≠ i := fun e => hj (e.symm ▸ hi)
            have nlt : ¬ j < i := fun lt => early j lt move ((uses_solved P j q).mp occ)
            exact .inr (by omega)
        · trivial
    · exact False.elim hi

theorem present_iff (A : Alphabet rank) : Trailing U T (present P) ↔ Fresh U T P :=
  (Information.criterion A (solved_mgu P)).trans (scope_iff U T P)

theorem projection_iff (A : Alphabet rank) {E : Matrix rank n B} (h : projects E = inst P) :
    Trailing U T E ↔ Fresh U T P := by
  rw [← present_iff U T P A,trailing_iff U T E A.base,trailing_iff U T _ A.base,
    projects_present,h]

end JCA.Designated
