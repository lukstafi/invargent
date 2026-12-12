import JCA.Certificate.Generators.Decode

namespace JCA.Certificate.Generators
open Pattern Classical
variable {S : Type} {rank : S → Nat} {n : Nat}
variable (z : Zero rank) (μ : Bodies rank n) (M : List (Term rank n))

/-- A constructor has two chances to be retained. Inspection of the raw
    term always keeps it. Inspection of an equal value elsewhere keeps
    its value, allowing a different expression over the local inputs. -/
noncomputable def change : Term rank n → Term rank n
  | .hole x => .hole x
  | .node g args =>
    if node g args ∈ M then node g (fun j => change (args j))
    else fill z (M.map (sub μ)) μ (node g args)

theorem change_node {g : S} {args : Fin (rank g) → Term rank n} (h : node g args ∈ M) :
    change z μ M (.node g args) = .node g (fun j => change z μ M (args j)) := by
  rw [change,if_pos h]

theorem change_scope {x : Fin n} {t : Term rank n} (h : occurs x (change z μ M t)) :
    occurs x t := by
  induction t with
  | hole x => exact h
  | node g args ih =>
    rw [change] at h
    split at h
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,ih i hi⟩
    · exact fill_scope _ _ _ h

theorem change_eval (t : Term rank n) :
    (change z μ M t).sub (inputs z (M.map (sub μ)) μ) =
      shrink z (M.map (sub μ)) (t.sub μ) := by
  induction t with
  | hole x => rfl
  | node g args ih =>
    rw [change]
    split
    · rename_i h
      have hit : (node g args).sub μ ∈ M.map (sub μ) := List.mem_map.mpr ⟨_,h,rfl⟩
      simp only [sub] at hit
      simp only [sub,shrink_mark _ _ hit,ih]
    · exact fill_eval _ _ _ _

noncomputable def reconstruction : Rebuild μ M where
  change := change z μ M
  ν := inputs z (M.map (sub μ)) μ
  shrink := shrink z (M.map (sub μ))
  hole _ := rfl
  node := change_node z μ M
  scope := change_scope z μ M
  eval := change_eval z μ M
  rigid _ := rfl
  inputs _ := rfl

end JCA.Certificate.Generators
