import JCA.TwoVars.ShortPalette

namespace JCA.TwoVars.Short
open Chains TwoRigid Stacks

variable {Q A : Type} (M : List (Edge Q A)) (z : Config Q A)
  (qs : Binary.Cover Q) (as : Binary.Cover A) [DecidableEq A]
  {i : Hue} {u v x y : Value M}

local notation "P" => spec M z qs as

theorem terminal (c : Symbol (Ink M) (Tag M))
    (h : (P).TestTree false (.leaf c) (.tape i))
    (g : Linked P (.leaf c) (.fork x y)) :
    x = dst false (paint M i (StackLog.record M z)) := by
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
    (P).TestTree false u (.block i .step) ∧ (P).TestTree false v (.tape (next i)) := by
  generalize state : Tag.tape i = d at h
  cases h with
  | @node _ _ a b l r =>
    obtain ⟨rfl,rfl⟩ := combine_tape M (l := a) (r := b) state.symm
    exact ⟨l,r⟩

theorem first (h : (P).TestTree false u (.tape i)) (g : Linked P u (.fork x y)) :
    Painted M i x := by
  cases u with
  | leaf c =>
    rw [terminal M z qs as c h g]
    exact Painted.mono (.inl rfl) _
  | fork l r =>
    exact block M z qs as (cell M z qs as h).1 (link_fork g).1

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
  have b := check_state (cell M z qs as h).2 pre
  exact ((distinct i).1 (Tag.tape.inj (a.trans b.symm))).elim

end JCA.TwoVars.Short
