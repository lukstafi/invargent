import JCA.FixedSamples.Blocks

namespace JCA.FixedSamples
open DAG Programs

variable {A V : Type} [DecidableEq A] [DecidableEq V] [Nonempty V]
    (xs : Roster A) (vs : Space V) (d h : A → A) (ok : A → V → Bool)

theorem fine_iff (a b : A) (r : List V) :
    r ∈ fine xs vs d h ok a b ↔
      ∃ f, (∀ x, h x = a → d x = b → ok x (f x)) ∧ used xs vs d h f a b = r := by
  have nd : (block xs d h a b).Nodup := List.Pairwise.filter _ xs.unique
  simp only [fine,gather_iff _ _ _ _ nd,used,offer,in_block,List.mem_filter,vs.complete,
    true_and,and_imp]

theorem middle_iff (a : A) (r : List (Mid V)) :
    r ∈ middle xs vs d h ok a ↔
      ∃ f, (∀ x, h x = a → ok x (f x)) ∧ joined xs vs d h f a = r := by
  simp only [middle,gather_iff _ _ _ _ xs.unique,xs.complete,forall_const,fine_iff]
  constructor
  · rintro ⟨rows,good,rfl⟩
    obtain ⟨cells,localOK⟩ := Classical.skolem.mp good
    let f := fun x => cells (d x) x
    have eq : used xs vs d h f a = rows := by
      funext b
      rw [← (localOK b).2]
      exact used_congr xs vs d h fun x _ hx => by simp [f,hx]
    exact ⟨f,fun x hx => (localOK _).1 x hx rfl,by rw [joined,eq]⟩
  · rintro ⟨f,good,rfl⟩
    exact ⟨used xs vs d h f a,fun _ => ⟨f,fun x hx _ => good x hx,rfl⟩,rfl⟩

/-- Local choices in disjoint blocks assemble into one labelling. No
    labelling of all points is enumerated by the algorithm. -/
theorem tables_iff (r : List (Endpoints V)) :
    r ∈ tables xs vs d h ok ↔
      ∃ f, (∀ x, ok x (f x)) ∧ recorded xs vs d h f = r := by
  simp only [tables,gather_iff _ _ _ _ xs.unique,xs.complete,forall_const,middle_iff]
  constructor
  · rintro ⟨rows,good,rfl⟩
    obtain ⟨cells,localOK⟩ := Classical.skolem.mp good
    let f := fun x => cells (h x) x
    have eq : joined xs vs d h f = rows := by
      funext a
      rw [← (localOK a).2]
      exact joined_congr xs vs d h fun x hx => by simp [f,hx]
    exact ⟨f,fun x => (localOK _).1 x rfl,by rw [recorded,eq]⟩
  · rintro ⟨f,good,rfl⟩
    exact ⟨joined xs vs d h f,fun _ => ⟨f,fun x _ => good x,rfl⟩,rfl⟩

end JCA.FixedSamples
