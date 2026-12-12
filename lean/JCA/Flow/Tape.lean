import JCA.Flow.Shared

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

open TwoVars (Hue next distinct unique Linked)
open TwoVars.Short (link_input link_check link_pair link_fork check_state)

variable (z : Data C) [DecidableEq S]
  {i : Hue} {u v x y : Value C S}

local notation "P" => spec D z

theorem terminal (c : Symbol (Ink C) (Tag S))
    (h : (P).TestTree false (.leaf c) (.tape i))
    (g : Linked P (.leaf c) (.fork x y)) :
    x = dst false (paint i (z)) := by
  generalize state : Tag.tape i = d at h
  cases h with
  | input =>
    rename_i c
    rcases c with ⟨j,t⟩|j
    · contradiction
    · change Tag.tape i = Tag.tape j at state
      cases state
      rcases link_input g with e | ⟨_,e⟩ | ⟨b,e⟩
      · contradiction
      · contradiction
      · cases b
        · exact (Data.fork.inj e).1
        · cases e
  | literal => cases link_check g

theorem cell (h : (P).TestTree false (.fork u v) (.tape i)) :
    (P).TestTree false u (.block i D.accept) ∧ (P).TestTree false v (.tape (next i)) := by
  generalize state : Tag.tape i = d at h
  cases h with
  | @node _ _ a b l r =>
    obtain ⟨rfl,rfl⟩ := combine_tape D (l := a) (r := b) state.symm
    exact ⟨l,r⟩

theorem first (h : (P).TestTree false u (.tape i)) (g : Linked P u (.fork x y)) :
    Painted i x := by
  cases u with
  | leaf c =>
    rw [terminal D z c h g]
    exact Painted.mono (.inl rfl) _
  | fork l r =>
    exact block D z (cell D z h).1 (link_fork g).1

/-- The output shared by this tape and its tail cannot collapse. A
    single check would have to report two different tape states. -/
theorem expose (h : (P).TestTree false (.fork u v) (.tape i))
    (pre : Linked P v y) (post : Linked P (.fork u v) y) :
    ∃ a b, y = .fork a b ∧ Linked P u a ∧ Linked P v b := by
  obtain ⟨l,r,p,q,e⟩ := link_pair post
  by_cases same : (P).right l r = .fork l r
  · exact ⟨l,r,e.trans same,p,q⟩
  have check : ∃ j t, y = .leaf (.check j t) := by
    rw [e]
    unfold Spec.right at same ⊢
    split at same
    · split at same
      · next h => simp [h]
      · contradiction
    · contradiction
  obtain ⟨j,t,rfl⟩ := check
  have a := check_state h post
  have b := check_state (cell D z h).2 pre
  exact ((distinct i).1 (Tag.tape.inj (a.trans b.symm))).elim

end JCA.Flow
