import JCA.Flow.Palette

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

open TwoVars (Hue hues next)

inductive Tag (S : Type) where
  | block (i : Hue) (s : S)
  | tape (i : Hue)
  | bad
  deriving DecidableEq

def inks : Binary.Cover (Ink C) where
  items := hues.items.flatMap fun i =>
    .inr i :: D.machine.constants.items.map (fun c => .inl (i,c))
  complete := by
    rintro (⟨i,a⟩|i)
    · exact List.mem_flatMap.mpr ⟨i,hues.complete _,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨a,D.machine.constants.complete _,rfl⟩)⟩
    · exact List.mem_flatMap.mpr ⟨i,hues.complete _,.head _⟩

def tags : Binary.Cover (Tag S) where
  items := .bad :: hues.items.flatMap fun i =>
    .tape i :: D.machine.states.items.map (.block i)
  complete := by
    intro k
    cases k with
    | bad => exact .head _
    | tape i => exact .tail _ (List.mem_flatMap.mpr ⟨i,hues.complete _,.head _⟩)
    | block i k =>
      exact .tail _ (List.mem_flatMap.mpr ⟨i,hues.complete _,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k,D.machine.states.complete _,rfl⟩)⟩)

def classify : Ink C → Tag S
  | .inr i => .tape i
  | .inl (i,a) => .block i (D.machine.leaf a)

variable [DecidableEq S]

def combine : Tag S → Tag S → Tag S
  | .block i l,.block j r => if i = j then .block i (D.machine.fork l r) else .bad
  | .block i s,.tape j => if s = D.accept ∧ j = next i then .tape i else .bad
  | _,_ => .bad

def parser : TreeTest.Machine (Ink C) (Tag S) :=
  ⟨inks D,tags D,classify D,combine D⟩

def spec (z : Data C) : Spec (Ink C) (Tag S) :=
  ⟨parser D,.tape 0,view D z⟩

theorem combine_block {l r : Tag S} {i : Hue} {k : S} (h : combine D l r = .block i k) :
    ∃ a b, l = .block i a ∧ r = .block i b ∧ D.machine.fork a b = k := by
  unfold combine at h
  split at h
  · split at h
    · next e => cases e; cases h; exact ⟨_,_,rfl,rfl,rfl⟩
    · contradiction
  · split at h <;> contradiction
  · contradiction

theorem combine_tape {l r : Tag S} {i : Hue} (h : combine D l r = .tape i) :
    l = .block i D.accept ∧ r = .tape (next i) := by
  unfold combine at h
  split at h
  · split at h <;> contradiction
  · split at h
    · next h' => cases h; rw [h'.1,h'.2]; exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

theorem eval_paint (i : Hue) (t : Data C) :
    (parser D).eval (paint i t) = .block i (D.machine.eval t) := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change combine D ((parser D).eval (paint i l)) ((parser D).eval (paint i r)) = _
    rw [ih,jh,combine,if_pos rfl]
    rfl

theorem recover_block {s : Data (Ink C)} {i : Hue} {k : S}
    (h : (parser D).eval s = .block i k) :
    ∃ t, s = paint i t ∧ D.machine.eval t = k := by
  induction s generalizing k with
  | leaf a =>
    rcases a with ⟨j,c⟩|j
    · cases h; exact ⟨.leaf c,rfl,rfl⟩
    · contradiction
  | fork l r ih jh =>
    obtain ⟨a,b,u,v,rfl⟩ := combine_block D (l := (parser D).eval l) (r := (parser D).eval r) h
    obtain ⟨s,rfl,rfl⟩ := ih u
    obtain ⟨t,rfl,rfl⟩ := jh v
    exact ⟨.fork s t,rfl,rfl⟩

end JCA.Flow
