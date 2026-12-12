import JCA.Flow.Parser

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

open TwoVars (Hue next distinct unique Linked)
open TwoVars.Short (link_input link_check link_pair link_fork check_state)

abbrev Value (C S : Type) := Raw (Ink C) (Tag S)

/-- Beside the two intended output hues, one column may contain input
    literals or computed states. Both retain the hue of this column. -/
inductive Painted (i : Hue) : Value C S → Prop
  | input (c : C) : Painted i (.leaf (.input (.inl (i,c))))
  | check (b : Bool) (k : S) : Painted i (.leaf (.check b (.block i k)))
  | output {j : Hue} (c : C) :
      j = i ∨ j = next i → Painted i (.leaf (.output false (.inl (j,c))))
  | fork {l r} : Painted i l → Painted i r → Painted i (.fork l r)

variable {i j : Hue} {u v : Value C S}

theorem Painted.mono (h : j = i ∨ j = next i) (r : Data C) :
    Painted (S := S) i (dst false (paint j r)) := by
  induction r with
  | leaf c => exact .output c h
  | fork _ _ a b => exact .fork a b

/-- Neighbouring columns rule out all literal shortcuts. Each shared
    leaf is an actual output carrying the second column's hue. -/
theorem shared (l : Painted i u) (r : Painted (next i) u) :
    ∃ t, u = dst false (paint (next i) t) := by
  induction l with
  | input c =>
    generalize e : next i = d at r
    cases r
    exact ((distinct i).1 e.symm).elim
  | check b k =>
    generalize e : next i = d at r
    cases r
    exact ((distinct i).1 e.symm).elim
  | @output j c h =>
    cases r with
    | output _ g =>
      have eq := unique i j h g
      subst j
      exact ⟨.leaf c,rfl⟩
  | fork _ _ ih jh =>
    cases r with
    | fork a b =>
      obtain ⟨s,rfl⟩ := ih a
      obtain ⟨t,rfl⟩ := jh b
      exact ⟨.fork s t,rfl⟩

variable (z : Data C) [DecidableEq S]

local notation "P" => spec D z

theorem joined (l : Painted i u) (r : Painted i v) : Painted i ((spec D z).right u v) := by
  unfold Spec.right
  split
  · next b s d t =>
    split
    · cases l
      cases r
      rw [show (spec D z).machine.fork = combine D from rfl,combine,if_pos rfl]
      exact .check _ _
    · exact .fork l r
  · exact .fork l r

theorem block {k : S} (h : (spec D z).TestTree false u (.block i k))
    (g : Linked P u v) : Painted i v := by
  induction u generalizing v k with
  | leaf a =>
    generalize state : Tag.block i k = d at h
    cases h with
    | input =>
      rename_i c
      rcases c with ⟨j,t⟩|j
      · change Tag.block i k = Tag.block j (D.machine.leaf t) at state
        cases state
        rcases link_input g with e | ⟨b,e⟩ | ⟨b,e⟩
        · rw [e]; exact .input _
        · rw [e]; exact .check _ _
        · rw [e]
          exact Painted.mono (j := if b then next i else i)
            (by cases b <;> simp) (D.view b t)
      · contradiction
    | literal =>
      subst d
      rw [link_check g]
      exact .check _ _
  | fork l r ih jh =>
    generalize state : Tag.block i k = d at h
    cases h with
    | @node _ _ s t a b =>
      obtain ⟨p,q,rfl,rfl,rfl⟩ := combine_block D (l := s) (r := t) state.symm
      obtain ⟨_,_,p,q,rfl⟩ := link_pair g
      exact joined D z (ih a p) (jh b q)

end JCA.Flow
