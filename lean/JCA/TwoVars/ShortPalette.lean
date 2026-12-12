import JCA.TwoVars.ShortLink
import JCA.TwoVars.Complete

namespace JCA.TwoVars.Short
open Chains TwoRigid Stacks

variable {Q A : Type} (M : List (Edge Q A))
abbrev Value := Raw (Ink M) (Tag M)

/-- Beside the two intended output hues, one column may contain input
    literals or computed states. Both retain the hue of this column. -/
inductive Painted (i : Hue) : Value M → Prop
  | input (c : StackLog.Token M) : Painted i (.leaf (.input (.inl (i,c))))
  | check (b : Bool) (k : StackLog.Kind M) : Painted i (.leaf (.check b (.block i k)))
  | output {j : Hue} (c : StackLog.Token M) :
      j = i ∨ j = next i → Painted i (.leaf (.output false (.inl (j,c))))
  | fork {l r} : Painted i l → Painted i r → Painted i (.fork l r)

variable {M} {i j : Hue} {u v : Value M}

theorem Painted.mono (h : j = i ∨ j = next i) (r : StackLog.Log M) :
    Painted M i (dst false (paint M j r)) := by
  induction r with
  | leaf c => exact .output c h
  | fork _ _ a b => exact .fork a b

/-- Neighbouring columns rule out all literal shortcuts. Each shared
    leaf is an actual output carrying the second column's hue. -/
theorem shared (l : Painted M i u) (r : Painted M (next i) u) :
    ∃ t, u = dst false (paint M (next i) t) := by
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

variable (M) (z : Config Q A) (qs : Binary.Cover Q) (as : Binary.Cover A) [DecidableEq A]

local notation "P" => spec M z qs as

theorem joined (l : Painted M i u) (r : Painted M i v) : Painted M i ((spec M z qs as).right u v) := by
  unfold Spec.right
  split
  · next b s d t =>
    split
    · cases l
      cases r
      rw [show (spec M z qs as).machine.fork = combine M from rfl,combine,if_pos rfl]
      exact .check _ _
    · exact .fork l r
  · exact .fork l r

theorem block {k : StackLog.Kind M} (h : (spec M z qs as).TestTree false u (.block i k))
    (g : Linked P u v) : Painted M i v := by
  induction u generalizing v k with
  | leaf a =>
    generalize state : Tag.block i k = d at h
    cases h with
    | input =>
      rename_i c
      rcases c with ⟨j,t⟩|j
      · change Tag.block i k = Tag.block j (StackLog.start M t) at state
        cases state
        rcases link_input g with e | ⟨b,e⟩ | ⟨b,e⟩
        · rw [e]; exact .input _
        · rw [e]; exact .check _ _
        · rw [e]
          exact Painted.mono (j := if b then next i else i)
            (by cases b <;> simp) (StackLog.image M z b t)
      · contradiction
    | literal =>
      subst d
      rw [link_check g]
      exact .check _ _
  | fork l r ih jh =>
    generalize state : Tag.block i k = d at h
    cases h with
    | @node _ _ s t a b =>
      obtain ⟨p,q,rfl,rfl,rfl⟩ := combine_block M (l := s) (r := t) state.symm
      obtain ⟨_,_,p,q,rfl⟩ := link_pair g
      exact joined M z qs as (ih a p) (jh b q)

end JCA.TwoVars.Short
