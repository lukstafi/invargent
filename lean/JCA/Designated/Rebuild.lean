import JCA.Designated.Generate

namespace JCA.Designated.Frontier
open Pattern Certificate Classical

variable {S : Type} {rank : S → Nat} {n : Nat}

def sites (M roots : List (Term rank n)) := M.flatMap Generators.children ++ roots

def proper : Term rank n → Bool
  | .node .. => true
  | .hole _ => false

def phase (z : Zero rank) (M roots : List (Term rank n)) (μ σ : Bodies rank n) : Phase rank n where
  z := z
  σ := σ
  marks := Generators.holes rank n ++ List.ofFn μ ++ (sites M roots).map (sub μ)
  fixed := (M.filter proper).map (sub μ)
  later := ((M.filter proper).map (sub μ)).map (sub σ)
  holes := fun x => List.mem_append_left _ (List.mem_append_left _ (Generators.hole_mem x))
  children := by
    intro g args h i
    obtain ⟨t,m,eq⟩ := List.mem_map.mp h
    obtain ⟨mt,yes⟩ := List.mem_filter.mp m
    apply List.mem_append_right
    cases t with
    | hole x => contradiction
    | node f xs =>
      rw [sub] at eq
      cases eq
      exact List.mem_map.mpr ⟨_,List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_,mt,List.mem_ofFn.mpr ⟨i,rfl⟩⟩),rfl⟩
  keep := fun t m => List.mem_map.mpr ⟨t,m,rfl⟩

variable (z : Zero rank) (M roots : List (Term rank n)) (μ σ : Bodies rank n)

noncomputable def newInput (x) := (phase z M roots μ σ).first (μ x)

noncomputable def repair (t : Term rank n) :=
  Generators.decode z (newInput z M roots μ σ) (fun i => occurs i t)
    ((phase z M roots μ σ).first (t.sub μ))

theorem repair_eval (t : Term rank n) :
    (repair z M roots μ σ t).sub (newInput z M roots μ σ) =
      (phase z M roots μ σ).first (t.sub μ) := by
  let P := phase z M roots μ σ
  have inside (t') (h : ∃ i, occurs i t ∧ μ i = t') : t' ∈ P.marks := by
    obtain ⟨i,_,rfl⟩ := h
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have made := P.generate inside _ (made_sub μ t (fun _ h => h))
  apply made_decode
  apply made.compose
  rintro _ ⟨_,⟨i,h,rfl⟩,rfl⟩
  exact .leaf ⟨i,h,rfl⟩

noncomputable def change : Term rank n → Term rank n
  | .hole i => hole i
  | .node g args =>
    if node g args ∈ M then node g (fun i => change (args i))
    else repair z M roots μ σ (node g args)

theorem change_node {g : S} {args : Fin (rank g) → Term rank n} (m : node g args ∈ M) :
    change z M roots μ σ (node g args) = node g (fun i => change z M roots μ σ (args i)) := by
  rw [change,if_pos m]

theorem change_scope (t : Term rank n) (x) (h : occurs x (change z M roots μ σ t)) :
    occurs x t := by
  induction t with
  | hole => exact h
  | node _ _ ih =>
    rw [change] at h
    split at h
    · obtain ⟨i,m⟩ := h
      exact ⟨i,ih i m⟩
    · exact Generators.scope _ _ _ _ _ h

theorem change_eval (t : Term rank n) :
    (change z M roots μ σ t).sub (newInput z M roots μ σ) =
      (phase z M roots μ σ).first (t.sub μ) := by
  induction t with
  | hole => rfl
  | node g args ih =>
    rw [change]
    split
    · rename_i m
      have yes : (node g args).sub μ ∈ (phase z M roots μ σ).fixed :=
        List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩
      rw [sub] at yes
      rw [sub,sub,Phase.first_keep _ yes]
      exact congrArg _ (funext ih)
    · exact repair_eval ..

noncomputable def first : Rebuild μ M where
  change := change z M roots μ σ
  ν := newInput z M roots μ σ
  shrink := (phase z M roots μ σ).first
  hole _ := rfl
  node := change_node z M roots μ σ
  scope := fun h => change_scope z M roots μ σ _ _ h
  eval := change_eval z M roots μ σ
  rigid := Phase.first_hole _
  inputs _ := rfl

variable (instanceOf : ∀ x, (μ x).sub σ = σ x)

include instanceOf in
theorem second_eval (t : Term rank n) :
    (change z M roots μ σ t).sub (phase z M roots μ σ).ν =
      (phase z M roots μ σ).second t := by
  let P := phase z M roots μ σ
  have law (s : Term rank n) : P.second (s.sub μ) = P.second s := by
    simp only [Phase.second,P,phase,sub_sub,funext instanceOf]
  have inputs (x) : (newInput z M roots μ σ x).sub P.ν = P.ν x :=
    (P.commute (μ x)).trans (law (hole x))
  have h := P.commute (t.sub μ)
  rw [← change_eval z M roots μ σ t,sub_sub,funext inputs,law] at h
  exact h

noncomputable def second (instanceOf : ∀ x, (μ x).sub σ = σ x) : Rebuild σ M where
  change := change z M roots μ σ
  ν := (phase z M roots μ σ).ν
  shrink := Generators.shrink z (phase z M roots μ σ).later
  hole _ := rfl
  node := change_node z M roots μ σ
  scope := fun h => change_scope z M roots μ σ _ _ h
  eval := second_eval z M roots μ σ instanceOf
  rigid _ := rfl
  inputs _ := rfl

end JCA.Designated.Frontier
