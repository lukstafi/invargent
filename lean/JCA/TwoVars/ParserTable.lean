import JCA.TwoVars.Phase

namespace JCA.TwoVars
open Chains TwoRigid Stacks

variable {Q A : Type} (M : List (Edge Q A))

/-- A block is a tree entirely over tokens painted in one colour.
    Its second component is the unpainted StackLog parser state.
    Only a terminal or a complete cell can start a tape. -/
inductive Tag
  | block (i : Hue) (k : StackLog.Kind M)
  | tape (i : Hue)
  | bad
  deriving DecidableEq

def hues : Binary.Cover Hue :=
  ⟨List.finRange _,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def inks (qs : Binary.Cover Q) (as : Binary.Cover A) : Binary.Cover (Ink M) where
  items := hues.items.flatMap fun i =>
    .inr i :: (StackLog.tokens M qs as).items.map (fun a => .inl (i,a))
  complete := by
    rintro (⟨i,a⟩|i)
    · exact List.mem_flatMap.mpr ⟨i,hues.complete _,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨a,(StackLog.tokens M qs as).complete _,rfl⟩)⟩
    · exact List.mem_flatMap.mpr ⟨i,hues.complete _,.head _⟩

def tags (as : Binary.Cover A) : Binary.Cover (Tag M) where
  items := .bad :: hues.items.flatMap fun i =>
    .tape i :: (StackLog.states M as).items.map (.block i)
  complete := by
    intro k
    cases k with
    | bad => exact .head _
    | tape i => exact .tail _ (List.mem_flatMap.mpr ⟨i,hues.complete _,.head _⟩)
    | block i k =>
      exact .tail _ (List.mem_flatMap.mpr ⟨i,hues.complete _,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k,(StackLog.states M as).complete _,rfl⟩)⟩)

theorem inks_length (qs : Binary.Cover Q) (as : Binary.Cover A) :
    (inks M qs as).items.length = 3 * (1 + (StackLog.tokens M qs as).items.length) := by
  simp only [inks,List.length_flatMap,List.length_cons,List.length_map]
  change (hues.items.map (Function.const Hue ((StackLog.tokens M qs as).items.length + 1))).sum = _
  rw [List.map_const,List.sum_replicate_nat,show hues.items.length = 3 by rfl,Nat.add_comm]

theorem tags_length (as : Binary.Cover A) :
    (tags M as).items.length = 1 + 3 * (1 + (StackLog.states M as).items.length) := by
  simp only [tags,List.length_cons,List.length_flatMap,List.length_map]
  change (hues.items.map (Function.const Hue ((StackLog.states M as).items.length + 1))).sum + 1 = _
  rw [List.map_const,List.sum_replicate_nat,show hues.items.length = 3 by rfl]
  omega

def classify : Ink M → Tag M
  | .inr i => .tape i
  | .inl (i,a) => .block i (StackLog.start M a)

variable [DecidableEq A]

def combine : Tag M → Tag M → Tag M
  | .block i l, .block j r =>
    if i = j then .block i (StackLog.join M l r) else .bad
  | .block i .step, .tape j =>
    if j = next i then .tape i else .bad
  | _, _ => .bad

def Recognizer (qs : Binary.Cover Q) (as : Binary.Cover A) [DecidableEq A] :
    TreeTest.Machine (Ink M) (Tag M) :=
  ⟨inks M qs as,tags M as,classify M,combine M⟩

theorem combine_block {l r : Tag M} {i : Hue} {k : StackLog.Kind M}
    (h : combine M l r = .block i k) :
    ∃ a b, l = .block i a ∧ r = .block i b ∧ StackLog.join M a b = k := by
  unfold combine at h
  split at h
  · split at h
    · next e =>
      cases e
      cases h
      exact ⟨_,_,rfl,rfl,rfl⟩
    · contradiction
  · split at h <;> contradiction
  · contradiction

theorem combine_tape {l r : Tag M} {i : Hue} (h : combine M l r = .tape i) :
    l = .block i .step ∧ r = .tape (next i) := by
  unfold combine at h
  split at h
  · split at h <;> contradiction
  · split at h
    · next h' =>
      cases h
      rw [h']
      exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

end JCA.TwoVars
