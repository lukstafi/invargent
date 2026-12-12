import Std

/- A finite generating set for an up-set in a preorder. Keep one
   representative per minimal equivalence class. -/
namespace InvarGenT.Lattice.Multi

structure Relation (α : Type) where
  le : α → α → Bool
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

namespace Relation
variable {α : Type} (R : Relation α)

def reverse : Relation α where
  le x y := R.le y x
  refl := R.refl
  trans h g := R.trans g h

def spans (xs ys : List α) := ∀ y ∈ ys, ∃ x ∈ xs, R.le x y

def antichain (xs : List α) := xs.Pairwise (fun x y => ¬R.le x y ∧ ¬R.le y x)

def minimal : List α → List α
  | [] => []
  | x :: xs =>
    let tail := minimal xs
    if tail.any (fun y => R.le y x) then tail
    else x :: tail.filter (fun y => !R.le x y)

theorem subset {xs : List α} {x : α} (h : x ∈ R.minimal xs) : x ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y xs ih =>
    rw [minimal] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun m =>
        ih (List.mem_filter.mp m).1)

theorem generates (xs : List α) : R.spans (R.minimal xs) xs := by
  induction xs with
  | nil => simp [spans]
  | cons x xs ih =>
    rw [minimal]
    split
    · rename_i yes
      intro y m
      rcases List.mem_cons.mp m with rfl | tail
      · exact List.any_eq_true.mp yes
      · exact ih _ tail
    · intro y m
      rcases List.mem_cons.mp m with rfl | tail
      · exact ⟨_,.head _,R.refl _⟩
      obtain ⟨z,mz,below⟩ := ih _ tail
      by_cases le : R.le x z
      · exact ⟨_,.head _,R.trans le below⟩
      · exact ⟨_,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mz,by simp [le]⟩),below⟩

theorem independent (xs : List α) : R.antichain (R.minimal xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [minimal]
    split
    · exact ih
    · rename_i no
      refine List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ ih⟩
      intro y m
      obtain ⟨mem,miss⟩ := List.mem_filter.mp m
      exact ⟨by simpa using miss, fun h => no (List.any_eq_true.mpr ⟨_,mem,h⟩)⟩

theorem unique {xs : List α} (ind : R.antichain xs)
    {x y : α} (mx : x ∈ xs) (my : y ∈ xs) (le : R.le x y) : x = y := by
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp ind
    rcases List.mem_cons.mp mx with rfl | hx <;>
      rcases List.mem_cons.mp my with rfl | hy
    · rfl
    · exact ((fresh _ hy).1 le).elim
    · exact ((fresh _ hx).2 le).elim
    · exact ih tail hx hy

theorem mates {xs ys : List α} (ind : R.antichain xs)
    (h : R.spans xs ys) (g : R.spans ys xs) :
    ∀ x ∈ xs, ∃ y ∈ ys, R.le x y ∧ R.le y x := by
  intro x mx
  obtain ⟨y,my,lo⟩ := g _ mx
  obtain ⟨z,mz,hi⟩ := h _ my
  have eq := R.unique ind mz mx (R.trans hi lo)
  exact ⟨y,my,eq ▸ hi,lo⟩

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,Nat.add_assoc]

/-- An antichain needs a different representative for each of its points.
    Each representative can carry a separate cost, e.g. a literal count. -/
theorem weighted {β : Type} {xs : List α} {ys : List β} (ind : R.antichain xs)
    (repr : β → α) (cost : α → Nat) (weight : β → Nat)
    (h : ∀ x ∈ xs, ∃ y ∈ ys, R.le x (repr y) ∧ R.le (repr y) x ∧ cost x ≤ weight y) :
    (xs.map cost).sum ≤ (ys.map weight).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨y,my,xy,_,bound⟩ := h _ (.head _)
    obtain ⟨before,after,rfl⟩ := List.mem_iff_append.mp my
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp ind
    have smaller : (xs.map cost).sum ≤ ((before ++ after).map weight).sum := by
      apply ih tail
      intro z mz
      obtain ⟨w,mw,zw,wz,c⟩ := h _ (List.mem_cons_of_mem _ mz)
      have ne : w ≠ y := fun eq => (fresh _ mz).1 (R.trans xy (eq ▸ wz))
      simp only [List.mem_append,List.mem_cons,ne,false_or] at mw
      exact ⟨w,List.mem_append.mpr mw,zw,wz,c⟩
    simp only [List.map_append,List.map_cons,sum_append,List.sum_cons] at *
    omega

theorem count {xs ys : List α} (ind : R.antichain xs)
    (h : ∀ x ∈ xs, ∃ y ∈ ys, R.le x y ∧ R.le y x) : xs.length ≤ ys.length := by
  have le := R.weighted (ys:=ys) ind id (fun _ => 1) (fun _ => 1) fun x mx => by
    obtain ⟨y,my,f,g⟩ := h _ mx
    exact ⟨y,my,f,g,Nat.le_refl _⟩
  simpa only [List.map_const',List.sum_replicate_nat,Nat.mul_one] using le

theorem optimal {xs ys : List α} (h : R.spans xs ys) (g : R.spans ys xs) :
    (R.minimal xs).length ≤ ys.length := by
  apply R.count (R.independent xs)
  apply R.mates (R.independent xs) _ (fun x m => g _ (R.subset m))
  intro y m
  obtain ⟨x,hx,xy⟩ := h _ m
  obtain ⟨z,hz,zx⟩ := R.generates xs _ hx
  exact ⟨z,hz,R.trans zx xy⟩

end Relation
end InvarGenT.Lattice.Multi
