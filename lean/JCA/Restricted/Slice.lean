import JCA.Restricted.Outline

namespace JCA.Restricted.Flat
open Programs Pattern

variable {S X Y H B : Type} {r : S → Nat} (P : Program r X)

variable [DecidableEq S]

/-- At an unobserved position, use one common fresh parameter. At a
    nullary position keep the entire old value. -/
def slice (base : P.Ty) : P.Term B → P.Ty → P.Ty
  | .hole _, _ => base
  | .node s f, .node d g =>
    if h : d = s then
      let u : Fin (P.rank s) → P.Ty := h ▸ g
      .node s fun j => slice base (f j) (u j)
    else .node d g

theorem slice_leaf (b : P.Ty) {s : Symbol S} (f : Fin (P.rank s) → P.Term B)
    (h : P.rank s = 0) (u : P.Ty) : slice P b (node s f) u = u := by
  cases u with
  | node d g =>
    by_cases e : d = s
    · subst d
      rw [slice,dif_pos rfl]
      dsimp only
      congr 1; funext j; have := j.isLt; omega
    · rw [slice,dif_neg e]

omit [DecidableEq S] in
theorem sub_result (f : H → P.Term B) : P.result.sub f = P.result := by
  simp only [Program.result,sub]
  congr 1; funext i; exact nomatch i

theorem slice_eval (b : P.Ty) (q : P.Term H) (σ : H → P.Term B) (θ : H → P.Ty) :
    slice P b ((skeleton P q).sub σ) (q.eval θ) =
      q.eval (fun y => slice P b (σ y) (θ y)) := by
  induction q with
  | hole => rfl
  | node s args ih =>
    rw [skeleton,eval,eval]
    split
    · rename_i h
      rw [sub_result,Program.result,slice_leaf _ _ _ rfl]
      congr 1; funext j; have := j.isLt; omega
    · rw [sub,slice,dif_pos rfl]
      exact congrArg _ (funext ih)

def cut : P.Term B → P.Term H → P.Term (Option H)
  | .hole _,_ => hole none
  | .node _ _,.hole y => hole (some y)
  | .node s f,.node d g =>
    if h : d = s then
      let u : Fin (P.rank s) → P.Term H := h ▸ g
      .node s fun j => cut (f j) (u j)
    else .node d fun j => (g j).sub fun y => hole (some y)

theorem slice_result (b : P.Ty) (u : P.Ty) :
    slice P b (P.result : P.Term B) u = u := slice_leaf _ _ _ rfl _

omit [DecidableEq S] in
theorem at_cap {s : Symbol S} {f : Fin (P.rank s) → P.Term B}
    {θ : B → P.Ty} (eq : P.R = (node s f).eval θ) : P.rank s = 0 := by
  cases (Tree.node.inj eq).1
  rfl

theorem cut_spec (m : P.Term B) (q : P.Term H) (θ : B → P.Ty)
    (same : outline P q = m.eval θ) :
    Decision.height (cut P m q) ≤ Decision.height m ∧
    ∀ δ, (cut P m q).eval δ =
      slice P (δ none) m (q.eval fun x => δ (some x)) := by
  induction m generalizing q with
  | hole y =>
    simp only [cut,slice,eval]
    exact ⟨Nat.le_refl _,fun _ => trivial⟩
  | node s f ih =>
    cases q with
    | hole y =>
      rw [cut]
      exact ⟨by simp [Decision.height],fun δ =>
        (slice_leaf P _ f (at_cap P (θ := θ) same) _).symm⟩
    | node d g =>
      rw [outline,skeleton] at same
      split at same
      · rename_i leaf
        rw [P.result_eval] at same
        have z := at_cap P same
        constructor
        · refine Nat.le_trans ((Decision.height_iff (k := 1) _).mp ?_)
            (by simp [Decision.height])
          rw [cut]
          split <;> intro j <;> have := j.isLt <;> omega
        · intro δ
          rw [slice_leaf P _ _ z,cut]
          split
          · rename_i e
            subst d
            rw [eval,eval]
            congr 1; funext j; have := j.isLt; omega
          · rw [eval,eval]
            congr 1; funext j; have := j.isLt; omega
      · rename_i branch
        have root := (Tree.node.inj same).1
        subst d
        have eq := eq_of_heq (Tree.node.inj same).2
        have each (j) := ih j (g j) (congrFun eq j)
        rw [cut,dif_pos rfl]
        constructor
        · rw [Decision.height,Decision.height,Nat.succ_le_succ_iff]
          apply max_le
          intro v h
          obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
          exact Nat.le_trans (each j).1 (le_max (List.mem_ofFn.mpr ⟨j,rfl⟩))
        · intro δ
          rw [eval,eval,slice,dif_pos rfl]
          exact congrArg _ (funext fun j => (each j).2 δ)

end JCA.Restricted.Flat
