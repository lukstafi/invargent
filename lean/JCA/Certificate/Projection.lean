import JCA.Certificate.Pack

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- Values of the written constructors keep their original root.
    At every other value keep just the recorded segments. -/
structure Plan (η : Inputs rank n) where
  packing : Packing rank
  marks : List (Tree rank)
  inputs : ∀ x, η x ∈ marks
  fixed : Tree rank → Prop
  children : ∀ {g : S} {xs : Fin (rank g) → Tree rank},
    fixed (.node g xs) → ∀ j, xs j ∈ marks
  choices : Choices rank
  correct : Correct (· ∈ marks) choices

namespace Plan

variable {η : Inputs rank n} (P : Plan η)

def level (p : Term rank n) (η : Inputs rank n) := (p.eval η).depth

theorem child {g : S} (args : Fin (rank g) → Term rank n) (i : Fin (rank g)) :
    level (args i) η < level (node g args) η :=
  Tree.shallower (g := g) (fun j => (args j).eval η) i

theorem selected {g : S} {args : Fin (rank g) → Term rank n} {ds : List Nat}
    (mem : ds ∈ P.choices (eval η (node g args))) :
    let t := pick ds (node g args)
    level t η < level (node g args) η ∧ t.eval η ∈ P.marks ∧
      ∀ σ : Bodies rank n, pick ds ((node g args).sub σ) = t.sub σ := by
  obtain ⟨w,seg⟩ := P.correct _ _ mem
  obtain ⟨value,agree⟩ := seg.aligned η P.inputs (p := node g args) rfl (by intro x h; cases h)
  exact ⟨by unfold level; rw [value]; exact seg.shorter,by rw [value]; exact seg.marked,agree⟩

open Classical in
noncomputable def project (p : Term rank n) : Term rank n :=
  match p with
  | .hole x => .hole x
  | .node g args =>
    let v := eval η (node g args)
    if P.fixed v then .node g fun j => project (args j)
    else P.packing.pack (fun ds =>
      if level (pick ds (node g args)) η < level (node g args) η
      then project (pick ds (node g args))
      else node g args) (P.choices v)
termination_by level p η
decreasing_by
  · exact child args _
  · assumption

@[simp] theorem hole (x : Fin n) : P.project (.hole x) = .hole x := by rw [project]

theorem keep {g : S} {args : Fin (rank g) → Term rank n}
    (yes : P.fixed (eval η (node g args))) :
    P.project (node g args) = node g fun i => P.project (args i) := by
  rw [project,if_pos yes]

theorem skip {g : S} {args : Fin (rank g) → Term rank n}
    (no : ¬ P.fixed (eval η (node g args))) :
    P.project (node g args) =
      P.packing.pack (fun ds => P.project (pick ds (node g args)))
        (P.choices (eval η (node g args))) := by
  rw [project,if_neg no]
  apply Packing.congr
  intro ds mem
  exact if_pos (P.selected mem).1

theorem scope (p : Term rank n) (x : Fin n) (h : occurs x (P.project p)) : occurs x p := by
  cases p with
  | hole => rwa [hole] at h
  | node g args =>
    by_cases yes : P.fixed (eval η (node g args))
    · rw [P.keep yes] at h
      obtain ⟨i,hi⟩ := h
      exact ⟨i,scope (args i) x hi⟩
    · rw [P.skip yes] at h
      obtain ⟨ds,mem,occ⟩ := P.packing.scope h
      exact pick_scope (scope (pick ds (node g args)) x occ)
termination_by level p η
decreasing_by
  all_goals subst_vars
  · exact child args _
  · exact (P.selected mem).1

/-- FSCD lem:pi. This equality is syntactic, even if the original
    substitution shares subterms between different coordinates. -/
theorem commutes (σ : Bodies rank n) (pres : (fun x => (σ x).eval η) = η)
    (p : Term rank n) :
    P.project (p.sub σ) = (P.project p).sub (fun x => P.project (σ x)) := by
  cases p with
  | hole x => rw [hole, sub, sub]
  | node g args =>
    let ys := fun j => (args j).sub σ
    have eq : eval η (node g ys) = eval η (node g args) := by
      change ((node g args).sub σ).eval η = _
      rw [eval_sub, pres]
    rw [sub]
    by_cases yes : P.fixed (eval η (node g args))
    · rw [P.keep yes,P.keep (eq.symm ▸ yes : P.fixed (eval η (node g ys))), sub]
      congr 1
      funext j
      exact commutes σ pres (args j)
    · rw [P.skip yes,P.skip (eq.symm ▸ yes : ¬ P.fixed (eval η (node g ys))),
        Packing.sub_pack,eq]
      apply Packing.congr
      intro ds mem
      have path := (P.selected mem).2.2 σ
      rw [sub] at path
      rw [path]
      exact commutes σ pres _
termination_by level p η
decreasing_by
  all_goals subst_vars
  · exact child args _
  · exact (P.selected mem).1

end Plan
end JCA.Certificate
