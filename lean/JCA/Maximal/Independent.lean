import JCA.Maximal.Ladder

namespace JCA.Maximal.Example.Ladder
open Pattern

def side : Name → Bool
  | .q | .left _ => true
  | _ => false

/-- Every leaf is a parameter from the given side. In particular every
    subtree has a leaf, so terms of opposite sides have no common subtree. -/
def Pure (k : Bool) : Term Name → Prop
  | .hole x => side x = k
  | .node g ps => Nonempty (Fin (rank g)) ∧ ∀ i, Pure k (ps i)

theorem disjoint (t : Term Name) (x : Pure true t) (y : Pure false t) : False := by
  induction t with
  | hole => exact Bool.noConfusion (x.symm.trans y)
  | node g ps ih =>
    obtain ⟨⟨i⟩,h⟩ := x
    exact ih i (h i) (y.2 i)

theorem purePair {k p q} (x : Pure k p) (y : Pure k q) : Pure k (pair p q) := by
  refine ⟨⟨(0 : Fin 2)⟩,?_⟩
  intro i
  rcases two i with rfl | rfl
  · exact x
  · exact y

theorem pureX (m : Nat) : Pure true (X m) := by
  induction m with
  | zero => exact purePair rfl rfl
  | succ m ih => exact purePair rfl ih

theorem pureY (m : Nat) : Pure false (Y m) := by
  rw [Y]
  refine purePair rfl ?_
  induction m with
  | zero => exact purePair rfl rfl
  | succ m ih => exact purePair rfl ih

variable {H : Type}

theorem pureSub {k} {σ : H → Term Name} {q : Term H}
    (p : Pure k (q.sub σ)) {x : H} (h : occurs x q) : Pure k (σ x) := by
  induction q with
  | hole y => cases (show x = y from h); exact p
  | node g ps ih =>
    obtain ⟨i,hi⟩ := h
    exact ih i (p.2 i) hi

/-- Any instance of the x coordinate of a generalization can coexist
    with any joint instance of its y and z coordinates. -/
theorem glue {σ : H → Term Name} {x y z : Term H} {m : Nat}
    (hx : x.sub σ = X m) (hy : y.sub σ = Y m) (hz : z.sub σ = Z)
    (ρ τ : H → Value) :
    ∃ θ, x.eval θ = x.eval ρ ∧ y.eval θ = y.eval τ ∧ z.eval θ = z.eval τ := by
  classical
  let θ : H → Value := fun u => if occurs u x then ρ u else τ u
  have xPure : Pure true (x.sub σ) := hx ▸ pureX m
  have other {t : Term H} (ht : Pure false (t.sub σ)) : t.eval θ = t.eval τ := by
    apply congr_eval
    intro u occ
    exact if_neg (fun h => disjoint _ (pureSub xPure h) (pureSub ht occ))
  refine ⟨θ,congr_eval _ (fun _ occ => if_pos occ),other ?_,other ?_⟩
  · rw [hy]; exact pureY m
  · rw [hz]; rfl

end JCA.Maximal.Example.Ladder
