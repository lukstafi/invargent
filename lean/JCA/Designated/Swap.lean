import JCA.Designated.Shallow

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η γ : Inputs rank n}
    (P : Plan η) (extra : ∀ i, γ i ∈ P.marks)

def swap : Plan γ where
  packing := P.packing
  marks := P.marks
  inputs := extra
  fixed := P.fixed
  children := P.children
  choices := P.choices
  correct := P.correct

/-- A witness maps the game values γ to the ordinary values η.
    Marking both tuples lets the two projections use the same paths. -/
theorem swap_sub (σ : Bodies rank n) (eq : (fun i => (σ i).eval γ) = η) (p : Term rank n) :
    (swap P extra).project (p.sub σ) =
      (P.project p).sub (fun i => (swap P extra).project (σ i)) := by
  let Q := swap P extra
  cases p with
  | hole => rw [P.hole,sub,sub]
  | node g args =>
    let ys := fun j => (args j).sub σ
    have same : eval γ (node g ys) = eval η (node g args) := by
      change ((node g args).sub σ).eval γ = _
      rw [eval_sub,eq]
    rw [sub]
    by_cases yes : P.fixed (eval η (node g args))
    · rw [P.keep yes,Q.keep (same.symm ▸ yes : P.fixed (eval γ (node g ys))),sub]
      apply congrArg (node g)
      funext j
      exact swap_sub σ eq _
    · rw [P.skip yes,Q.skip (same.symm ▸ yes : ¬ P.fixed (eval γ (node g ys))),
        Packing.sub_pack,same]
      apply Packing.congr
      intro ds mem
      have path := (P.selected mem).2.2 σ
      rw [sub] at path
      rw [path]
      exact swap_sub σ eq _
termination_by Plan.level p η
decreasing_by
  all_goals subst_vars
  · exact Plan.child args _
  · exact (P.selected mem).1

theorem swap_map (σ : Bodies rank n) (eq : (fun i => (σ i).eval γ) = η) (E : System rank n) :
    project (swap P extra) (E.map (Eqn.map σ)) =
      (project P E).map (Eqn.map fun i => (swap P extra).project (σ i)) := by
  simp only [project,List.map_map,Function.comp_def,projectEq,Eqn.map,swap_sub P extra σ eq]

theorem swap_eval (σ : Bodies rank n) (eq : (fun i => (σ i).eval γ) = η) :
    (fun i => ((swap P extra).project (σ i)).eval (swap P extra).witness) = P.witness := by
  funext i
  have h := swap_sub P extra σ eq (lift (η i))
  rw [sub_lift] at h
  have closed : ∀ j, ¬ occurs j (P.project (lift (η i))) :=
    fun j o => no_lift _ _ (P.scope _ _ o)
  have id (τ : Bodies rank n) : (P.project (lift (η i))).sub τ = P.project (lift (η i)) :=
    (congr_sub _ (fun j o => (closed j o).elim)).trans (sub_id _)
  rw [id] at h
  rw [(swap P extra).witness_eval,show (σ i).eval γ = η i from congrFun eq i,h,Plan.witness]
  exact congr_eval _ (fun j o => (closed j o).elim)

end JCA.Designated
