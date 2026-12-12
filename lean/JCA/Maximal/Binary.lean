import JCA.Maximal.Example

namespace JCA.Maximal.Example
open Pattern

variable {H K : Type}

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem eta (ps : Fin 2 → H) : args (ps 0) (ps 1) = ps := by
  funext i; rcases two i with rfl | rfl <;> rfl

theorem pair_injective {x y u v : Term H} (h : pair x y = pair u v) : x = u ∧ y = v := by
  have eq : args x y = args u v := eq_of_heq (Pattern.node.inj h).2
  exact ⟨congrFun eq 0,congrFun eq 1⟩

@[simp] theorem occurs_pair (h : H) (u v : Term H) :
    occurs h (pair u v) ↔ occurs h u ∨ occurs h v := by
  constructor
  · rintro ⟨i,e⟩
    rcases two i with rfl | rfl
    · exact .inl e
    · exact .inr e
  · rintro (e|e)
    · exact ⟨(0 : Fin 2),e⟩
    · exact ⟨(1 : Fin 2),e⟩

theorem sub_hole_inv {σ : H → Term K} {q : Term H} {x : K} (h : q.sub σ = hole x) :
    ∃ y, q = hole y ∧ σ y = hole x := by
  cases q with
  | hole y => exact ⟨y,rfl,h⟩
  | node => contradiction

theorem sub_pair_inv {σ : H → Term K} {q : Term H} {x y : Term K}
    (h : q.sub σ = pair x y) :
    (∃ z, q = hole z ∧ σ z = pair x y) ∨
    ∃ u v, q = pair u v ∧ u.sub σ = x ∧ v.sub σ = y := by
  cases q with
  | hole z => exact .inl ⟨z,rfl,h⟩
  | node g ps =>
    cases g with
    | atom => cases (Pattern.node.inj h).1
    | pair =>
      have eq : Pattern.node (rank := rank) .pair ps = pair (ps (0 : Fin 2)) (ps (1 : Fin 2)) :=
        congrArg (Pattern.node _) (eta ps).symm
      rw [eq,sub_pair] at h
      exact .inr ⟨_,_,eq,pair_injective h⟩

def update [DecidableEq H] (θ : H → Value) (x : H) (v : Value) : H → Value :=
  fun y => if y = x then v else θ y

@[simp] theorem update_self [DecidableEq H] (θ : H → Value) (x : H) (v : Value) :
    update θ x v x = v := if_pos rfl

theorem update_other [DecidableEq H] (θ : H → Value) {x y : H} (v : Value) (ne : y ≠ x) :
    update θ x v y = θ y := if_neg ne

theorem eval_update [DecidableEq H] {q : Term H} (θ : H → Value) {x : H} (v : Value)
    (fresh : ¬ occurs x q) : q.eval (update θ x v) = q.eval θ :=
  congr_eval q (fun _ occ => update_other _ _ (fun e => fresh (e ▸ occ)))

theorem fresh_of_sub {σ : H → Term K} {x : H} {y : K} {p : Term H} {q : Term K}
    (hx : σ x = hole y) (hp : p.sub σ = q) (hy : ¬ occurs y q) : ¬ occurs x p := by
  intro h
  apply hy
  rw [← hp,occurs_sub]
  exact ⟨x,h,by rw [hx]; rfl⟩

end JCA.Maximal.Example
