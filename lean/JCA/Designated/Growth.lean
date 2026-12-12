import JCA.Designated.Temporal

namespace JCA.Designated.Tracks
open Raw

variable {S : Type} {rank : S → Nat} (root : Tree rank)

/-- One rule per constructor, even if root is itself compound. -/
def grow (x y : Tree rank) :=
  x = root ∧ ∃ g, y = Tree.node g (fun _ => root)

def level : Nat → Tree rank → Prop
  | 0, t => t = root
  | k+1, t => ∃ s, level k s ∧ Parallel (grow root) s t

theorem padded {k l : Nat} {t} (h : level root k t) (le : k ≤ l) : level root l t := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨_,ih,.stay _⟩

theorem sublevels {k : Nat} {g : S} {args : Fin (rank g) → Tree rank}
    (h : ∀ i, level root k (args i)) : level root (k+1) (.node g args) := by
  induction k generalizing args with
  | zero =>
    have e : args = fun _ => root := funext h
    rw [e]
    exact ⟨root,rfl,.root ⟨rfl,g,rfl⟩⟩
  | succ k ih =>
    have each (i) : ∃ s, level root k s ∧ Parallel (grow root) s (args i) := h i
    exact ⟨_,ih (args := fun i => (each i).choose) (fun i => (each i).choose_spec.1),
      .children (fun i => (each i).choose_spec.2)⟩

theorem tree_growth (t : Tree rank) : level root t.nodes t := by
  induction t with
  | node g args ih =>
    exact sublevels root (fun i => padded root (ih i)
      (in_sum (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem trans {R : Rules rank} {x y z} (a : Reach R x y) (b : Reach R y z) : Reach R x z := by
  induction a with
  | done => exact b
  | next step _ ih => exact .next step (ih b)

theorem growth (t : Tree rank) : Reach (grow root) root t := by
  suffices ∀ k t, level root k t → Reach (grow root) root t from this _ _ (tree_growth root t)
  intro k
  induction k with
  | zero =>
    intro u h
    cases (show u = root from h)
    exact .done _
  | succ k ih =>
    rintro u ⟨v,w,s⟩
    exact trans (ih _ w) (.next s (.done _))

end JCA.Designated.Tracks
