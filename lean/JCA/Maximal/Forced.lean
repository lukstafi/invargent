import JCA.Maximal.Binary
import JCA.Maximal.UniformMax

namespace JCA.Maximal.Example.Forced
open Pattern
variable {H : Type} {Q : Triple H}

/-- Every activation has y = f(c,x). -/
def On (Q : Triple H) (i : Bool) (θ : H → Value) :=
  (Q 1).eval θ = f (c i) ((Q 0).eval θ)

def Relevant (Q : Triple H) :=
  ∀ i θ, On Q i θ → (Q 2).eval θ = c i

theorem activation (ok : Admissible U D C (inst Q)) (i : Bool) :
    ∃ θ, On Q i θ := by
  obtain ⟨g,⟨θ,e⟩,h⟩ := (ok.2 i).1
  have eq := (premise ..).mp h
  rw [e,e] at eq
  exact ⟨θ,eq⟩

theorem relevant (ok : Admissible U D C (inst Q)) : Relevant Q :=
  fun i θ h => (conclusion ..).mp
    ((ok.2 i).2 _ ⟨θ,fun _ => rfl⟩ ((premise ..).mpr h))

theorem varies {t : Term H} (ok : Admissible U D C (inst Q))
    (forced : ∀ i θ, On Q i θ → t.eval θ = c i) : ∃ p, t = hole p := by
  cases t with
  | hole p => exact ⟨p,rfl⟩
  | node s ps =>
    obtain ⟨_,a⟩ := activation ok false
    obtain ⟨_,b⟩ := activation ok true
    have eq := (Tree.node.inj (forced _ _ a)).1.symm.trans (Tree.node.inj (forced _ _ b)).1
    cases eq

/-- A visible subterm forced to the branch constant must be a bare
    parameter. It must also have a public coordinate of its own, since
    activation cannot fix an independent private input. -/
theorem represented {t : Term H} (ok : Uniform.Accepted U D C (inst Q))
    (visible : ∀ p, t = hole p → occurs p (Q 1))
    (forced : ∀ i θ, On Q i θ → t.eval θ = c i) :
    (t = Q 0 ∨ t = Q 2) ∧ ∃ p, t = hole p := by
  obtain ⟨p,rfl⟩ := varies (Uniform.ordinary ok) forced
  refine ⟨?_,p,rfl⟩
  have rep : ∃ j, Q j = hole p := by
    apply Classical.byContradiction
    intro no
    obtain ⟨θ,fix,h⟩ := Uniform.necessary alphabet ok false (fun _ => b)
    have eq := fix p ⟨⟨1,visible p rfl⟩,no⟩
    exact neq ((forced false θ ((premise ..).mp h)).symm.trans eq)
  obtain ⟨j,eq⟩ := rep
  have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases3 with rfl | rfl | rfl
  · exact .inl eq.symm
  · obtain ⟨θ,h⟩ := activation (Uniform.ordinary ok) false
    have e : (Q 1).eval θ = c false := eq.symm ▸ forced _ _ h
    have clash := (Tree.node.inj (e.symm.trans h)).1
    cases clash
  · exact .inr eq.symm

theorem no_bare_y (ok : Admissible U D C (inst Q)) {y : H} (hy : Q 1 = hole y) : False := by
  classical
  obtain ⟨z,hz⟩ := varies ok (relevant ok)
  obtain ⟨θ,h⟩ := activation ok false
  have distinct : z ≠ y := by
    rintro rfl
    have zy : (Q 2).eval θ = (Q 1).eval θ := by rw [hz,hy]
    have clash := (Tree.node.inj (((relevant ok _ _ h).symm.trans zy).trans h)).1
    cases clash
  have fresh : ¬ occurs y (Q 0) := by
    intro occ
    have le := occurs_size occ θ
    unfold On at h
    rw [hy,eval] at h
    rw [h] at le
    exact Nat.not_le_of_lt (Tree.smaller (rank := rank) (g := .pair) (args a ((Q 0).eval θ)) (1 : Fin 2)) le
  let τ := update (fun _ => b) y (f a ((Q 0).eval (fun _ => b)))
  have on : On Q false τ := by
    unfold On τ
    rw [hy,eval,update_self,eval_update _ _ fresh]
    rfl
  have bad := relevant ok _ _ on
  rw [hz,eval,show τ z = b from update_other _ _ distinct] at bad
  exact neq bad.symm

theorem shape (ok : Admissible U D C (inst Q)) :
    ∃ t u, Q 1 = pair t u := by
  cases e : Q 1 with
  | hole => exact (no_bare_y ok e).elim
  | node s ps =>
    cases s with
    | pair => exact ⟨_,_,congrArg (Pattern.node _) (eta ps).symm⟩
    | atom =>
      obtain ⟨θ,h⟩ := activation ok false
      unfold On at h
      rw [e,eval] at h
      cases (Tree.node.inj h).1

end JCA.Maximal.Example.Forced
