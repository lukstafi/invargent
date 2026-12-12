import JCA.TwoVars.ChoiceFork
import JCA.TwoRigid.FiveSpec

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type} (P : Spec C S)

private theorem split_fork {D : Type} {f : C → D} {l r : Data D} {x : Data C}
    (h : Data.fork l r = inject f x) :
    ∃ a b, x = .fork a b ∧ l = inject f a ∧ r = inject f b := by
  cases x with
  | leaf => cases h
  | fork a b => exact ⟨a,b,rfl,Data.fork.inj h⟩

private theorem inputs {l r : Raw C S} {x : Data C} (h : Spec.left l r = src x) :
    ∃ a b, x = .fork a b ∧ l = src a ∧ r = src b := by
  unfold Spec.left at h
  split at h
  · split at h
    · cases x <;> cases h
    · exact split_fork h
  · exact split_fork h

private theorem outputs {l r : Raw C S} {x : Data C} (h : P.right l r = dst false x) :
    ∃ a b, x = .fork a b ∧ l = dst false a ∧ r = dst false b := by
  unfold Spec.right at h
  split at h
  · split at h
    · cases x <;> cases h
    · exact split_fork h
  · exact split_fork h

/-- Erasing the output colour permits either emitter at a leaf.
    The two readings still exclude literal inputs and test symbols. -/
private theorem pick_leaf {a : Symbol C S} {t u : Data C}
    (h : read P false (.leaf a) = src t) (k : read P true (.leaf a) = dst false u) :
    Picks P t u := by
  rw [read_left,Spec.read] at h
  cases t with
  | fork => cases a <;> cases h
  | leaf c =>
    cases a with
    | input | test => cases u <;> cases k
    | emit b j =>
      obtain rfl : j = c := Symbol.input.inj (Data.leaf.inj h)
      change erase true (dst b (P.view b j)) = _ at k
      rw [erase_output] at k
      rw [←Five.dst_inj k]
      exact .leaf b j
    | _ => cases h

theorem picks_of_read {w : Raw C S} {t u : Data C}
    (h : read P false w = src t) (k : read P true w = dst false u) :
    Picks P t u := by
  induction w generalizing t u with
  | leaf => exact pick_leaf P h k
  | fork l r ih jh =>
    rw [read_fork] at h k
    obtain ⟨s,t,rfl,h₁,h₂⟩ := inputs h
    obtain ⟨a,b,rfl,k₁,k₂⟩ := outputs P k
    exact .fork (ih h₁ k₁) (jh h₂ k₂)

theorem picks_iff (t u : Data C) : Linked P (src t) (dst false u) ↔ Picks P t u := by
  constructor
  · rintro ⟨_,h,k⟩
    exact picks_of_read P h k
  · intro h
    induction h with
    | leaf b c =>
      refine ⟨.leaf (.emit b c),rfl,?_⟩
      exact erase_output b (P.view b c)
    | @fork s t u v _ _ ih jh =>
      obtain ⟨l,a,b⟩ := ih
      obtain ⟨r,c,d⟩ := jh
      refine ⟨.fork l r,?_,?_⟩
      · rw [read_fork,a,c]
        cases s <;> rfl
      · rw [read_fork,b,d]
        cases t <;> rfl

end JCA.TwoVars
