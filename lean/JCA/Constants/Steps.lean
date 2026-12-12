import JCA.Constants.Canonical

namespace JCA.Constants
open Pattern

variable {S X : Type} {rank : S → Nat} (only : ∀ s, rank s = 0)
    {p q u : Pattern rank X} {path : List Nat} {x : X}

include only in
theorem pivot_effect (walk : Walk p q path x u) :
    let a : Pivot rank X := ⟨path,x,u⟩
    path = [] ∧ p ≠ q ∧ p.sub a.bind = q.sub a.bind := by
  have fixed (v : Pattern rank X) (diff : hole x ≠ v) :
      v.sub (Pivot.bind ⟨[],x,v⟩) = v := by
    cases v with
    | hole y =>
      have ne : y ≠ x := fun eq => diff (congrArg hole eq.symm)
      simp [sub,Pivot.bind,ne]
    | node s args => rw [leaf_eq only,sub_lift]
  cases walk with
  | left _ _ diff => exact ⟨rfl,diff,by rw [fixed _ diff]; simp [sub,Pivot.bind]⟩
  | right _ _ diff => exact ⟨rfl,Ne.symm diff,by rw [fixed _ diff]; simp [sub,Pivot.bind]⟩
  | @down s _ _ i => have := i.isLt; have := only s; omega

open Classical in
noncomputable def mismatch (e : Eqn rank X) := if e.lhs = e.rhs then 0 else 1

noncomputable def active (D : Constraint rank X) := (D.map mismatch).sum

theorem active_bound (D : Constraint rank X) : active D ≤ D.length := by
  induction D with
  | nil => exact Nat.le_refl _
  | cons e D ih =>
    change mismatch e + active D ≤ D.length + 1
    unfold mismatch
    split <;> omega

variable {D : Constraint rank X} {ps : List (Pivot rank X)}
include only

theorem progress (a : Pivot rank X) (D : Constraint rank X) :
    active (D.map (Eqn.map a.bind)) ≤ active D ∧
      (a.InSystem D → active (D.map (Eqn.map a.bind)) < active D) := by
  induction D with
  | nil => exact ⟨Nat.le_refl _,by simp [Pivot.InSystem]⟩
  | cons e D ih =>
    have le : mismatch (e.map a.bind) ≤ mismatch e := by
      unfold mismatch Eqn.map
      split <;> split <;> simp_all
    change mismatch (e.map a.bind) + active (D.map (Eqn.map a.bind)) ≤ mismatch e + active D ∧
      (a.InSystem (e :: D) → mismatch (e.map a.bind) + active (D.map (Eqn.map a.bind)) <
        mismatch e + active D)
    refine ⟨Nat.add_le_add le ih.1,?_⟩
    rintro ⟨f,hf,w⟩
    rcases List.mem_cons.mp hf with rfl|mem
    · have eff := pivot_effect only w
      have eq : f.lhs.sub a.bind = f.rhs.sub a.bind := eff.2.2
      apply Nat.add_lt_add_of_lt_of_le _ ih.1
      simp [mismatch,Eqn.map,eff.2.1,eq]
    · exact Nat.add_lt_add_of_le_of_lt le (ih.2 ⟨_,mem,w⟩)

/-- No descent through a constructor is possible. Every step solves at
    least its pivot equation, including in a run with repeated equations. -/
theorem steps (run : Run D ps) : ps.length ≤ active D ∧ ∀ a ∈ ps, a.path = [] := by
  induction run with
  | done => exact ⟨Nat.zero_le _,by simp⟩
  | @step D a ps found _ ih =>
    refine ⟨Nat.lt_of_le_of_lt ih.1 ((progress only a D).2 found),?_⟩
    obtain ⟨e,_,w⟩ := found
    intro b h
    rcases List.mem_cons.mp h with rfl|mem
    · exact (pivot_effect only w).1
    · exact ih.2 b mem

omit only in
theorem untouched (away : x ∉ ps.map Pivot.var) : compose ps x = .hole x := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at away
    simp [compose,Pivot.bind,away.1,sub,ih away.2]

end JCA.Constants
