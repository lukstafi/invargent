import JCA.Instance.Enumeration

namespace JCA.Programs

/-- Each index and each quantified variable has one position. -/
structure Roster (X : Type) where
  items : List X
  complete : ∀ x, x ∈ items
  unique : items.Nodup

namespace Roster
variable {X : Type}

private theorem thin (xs : List X) :
    ∃ ys : List X, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[],List.nodup_nil,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,same⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,nd,?_⟩
      intro y
      rw [List.mem_cons,← same]
      exact ⟨Or.inr,fun o => o.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨h,nd⟩,fun y => by simp [same]⟩

noncomputable def ofList (xs : List X) (all : ∀ x, x ∈ xs) : Roster X where
  items := (thin xs).choose
  complete x := ((thin xs).choose_spec.2 x).mpr (all x)
  unique := (thin xs).choose_spec.1

noncomputable def ofCover (xs : Binary.Cover X) := ofList xs.items xs.complete

variable (xs : Roster X)

abbrev Id := Fin xs.items.length

noncomputable def key (x : X) : xs.Id := (List.mem_iff_get.mp (xs.complete x)).choose

@[simp] theorem at_key (x : X) : xs.items.get (xs.key x) = x :=
  (List.mem_iff_get.mp (xs.complete x)).choose_spec

theorem index_inj {i j : xs.Id} (same : xs.items.get i = xs.items.get j) : i = j := by
  have ne := List.pairwise_iff_getElem.mp xs.unique
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact (ne _ _ i.isLt j.isLt lt same).elim
  · exact Fin.ext eq
  · exact (ne _ _ j.isLt i.isLt gt same.symm).elim

@[simp] theorem key_at (i : xs.Id) : xs.key (xs.items.get i) = i :=
  xs.index_inj (xs.at_key _)

theorem key_inj {x y : X} (same : xs.key x = xs.key y) : x = y :=
  (xs.at_key _).symm.trans ((congrArg xs.items.get same).trans (xs.at_key _))

open Classical in
noncomputable def select (p : X → Prop) : Roster {x // p x} := by
  let f : X → Option {x // p x} := fun x => if h : p x then some ⟨x,h⟩ else none
  apply ofList (xs.items.filterMap f)
  intro y
  exact List.mem_filterMap.mpr ⟨y.val,xs.complete _,by simp [f,y.property]⟩

def order (stage : X → Nat) : Roster X where
  items := xs.items.mergeSort (fun x y => decide (stage x ≤ stage y))
  complete x := List.mem_mergeSort.mpr (xs.complete x)
  unique := (List.mergeSort_perm _ _).nodup_iff.mpr xs.unique

theorem earlier (stage : X → Nat) {x y : X} (h : stage x < stage y) :
    (xs.order stage).key x < (xs.order stage).key y := by
  let ys := xs.order stage
  have pair : ys.items.Pairwise (fun x y => decide (stage x ≤ stage y) = true) := by
    apply List.sorted_mergeSort
    · intro a b c; simp; omega
    · intro a b; simp; omega
  have ne : ys.key x ≠ ys.key y := by
    intro same
    have := ys.key_inj same
    subst y
    exact Nat.lt_irrefl _ h
  have forward (i j : ys.Id) (lt : i < j) :
      stage (ys.items.get i) ≤ stage (ys.items.get j) :=
    of_decide_eq_true (List.pairwise_iff_getElem.mp pair _ _ i.isLt j.isLt lt)
  change ys.key x < ys.key y
  rcases Nat.lt_trichotomy (ys.key x).val (ys.key y).val with lt | eq | gt
  · exact lt
  · exact (ne (Fin.ext eq)).elim
  have bad := forward (ys.key y) (ys.key x) gt
  rw [ys.at_key,ys.at_key] at bad
  omega

end Roster
end JCA.Programs
