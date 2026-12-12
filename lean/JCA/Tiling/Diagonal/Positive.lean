import JCA.Tiling.Diagonal.Blocks

namespace JCA.Tiling.Diagonal
open Torus

variable (n : Nat)

/-- Use the actual diagonal tiling and the constant-size recurrence
    for each exceptional-tile block. -/
def exampleBoards := spin (n+1) line

def display : Contents (n+1) 0 Tile
  | .block x _ => mark x
  | t => contents 0 (exampleBoards n) t

theorem display_glued : Glued domino (display n) where
  halves _ _ _ _ := rfl
  start _ _ _ := rfl
  split q i b p len := by
    have h := (glued_of_pins ((tiled (n+1)).layout.initial)).split q i b p len
    unfold child at h ⊢
    split at h <;> rename_i eq
    · rw [if_pos eq];exact h
    · rw [if_neg eq];exact h
  initial i := nomatch i

theorem display_initial (b : Bool) (p : Bits) (len : p.length = n) :
    display n (final (row (n+1))) (b::p) = display n (.block (head b) (Fin.last n).castSucc) p := by
  have cut := (display_glued n).final (row (n+1)) (b::p) (by simp [len,row_path])
  rw [row_path] at cut
  have read := spin_at (n := n+1) line true (address (n+1) 0) (b::p) (by simp) (by simp [len])
  exact cut.trans (read.trans (initial b p len))

def positive : Values n where
  src := pairs (exampleBoards n)
  tgt := display n
  legal := (supply (tiled (n+1)).layout).legal
  maps e := by
    have h := (supply (tiled (n+1)).layout).maps e
    cases e <;> exact h
  facts := by
    intro p q h
    cases h with
    | basic h => exact (holds_iff (n+1) domino _).mpr (display_glued n) p q h
    | leaf => rfl
    | grow x j =>
      apply (grow_iff n (display n) x j).mpr
      intro b p _
      cases b <;> simp [display]
    | attach => exact (attach_iff n (display n)).mpr (display_initial n)

def tiles := Bounded.bits.prod Bounded.bits

def extraId {p q} (h : Extra n p q) : (NetworkAt n).FactId (Extra n) := ⟨(p,q),h⟩

def count (n : Nat) := Torus.equations (n+1) 0 + 4 + 4*(n+1) + 1

def listing : Bounded ((NetworkAt n).FactId (Extra n)) (count n) :=
  ((((factList (n+1) domino).sum tiles).sum (tiles.prod (Bounded.fin (n+1)))).sum (Bounded.fin 1)).map
    (fun z => match z with
      | .inl (.inl (.inl a)) => extraId n (.basic a.property)
      | .inl (.inl (.inr x)) => extraId n (.leaf x)
      | .inl (.inr (x,j)) => extraId n (.grow x j)
      | .inr _ => extraId n .attach) (by
    rintro ⟨⟨p,q⟩,h⟩
    change Extra n p q at h
    cases h with
    | basic h => exact ⟨.inl (.inl (.inl ⟨(p,q),h⟩)),rfl⟩
    | leaf x => exact ⟨.inl (.inl (.inr x)),rfl⟩
    | grow x j => exact ⟨.inl (.inr (x,j)),rfl⟩
    | attach => exact ⟨.inr 0,rfl⟩)

noncomputable def family : (NetworkAt n).Index (Extra n) where
  inputs := (inputList (n+1) domino tiles.toCover).toCover
  outputs := (outputList (n+1) domino).toCover
  facts := (listing n).toCover
  inputEq := Classical.typeDecidableEq _
  outputEq := Classical.typeDecidableEq _

theorem positive_answer :
    HasPrefixAnswer (family n).U (family n).D (family n).C :=
  ((family n).prefix_iff (ranks (n+1) domino)).mpr ⟨(positive n).arrays⟩

theorem common :
    ∃ g, ∀ row, Holds ((family n).D row) g :=
  (family n).common_input (ranks (n+1) domino)

theorem size :
    let J := family n
    J.size ≤ inputBound (n+1) 0 4 + outputBound (n+1) 0 ∧
    ∀ row, (J.D row).length ≤ inputBound (n+1) 0 4 ∧
      (J.C row).length ≤ outputBound (n+1) 0 + count n := by
  intro J
  have inputs : J.inputs.items.length ≤ inputBound (n+1) 0 4 :=
    (inputList (n+1) domino tiles.toCover).limit
  have outputs : J.outputs.items.length ≤ outputBound (n+1) 0 := (outputList (n+1) domino).limit
  have facts : J.facts.items.length ≤ count n := (listing n).limit
  refine ⟨Nat.add_le_add inputs outputs,?_⟩
  intro row
  constructor
  · simpa only [Net.Index.D,List.length_map] using inputs
  · rw [Net.Index.C,List.length_append,List.length_map]
    apply Nat.add_le_add outputs
    cases row
    · exact Nat.zero_le _
    · simpa only [if_true,List.length_map] using facts

theorem shallow (J : (NetworkAt n).Index (Extra n)) (row : Bool) :
    Shallow (J.D row) ∧ InputsOnly J.U (J.D row) ∧ Shallow (J.C row) := by
  refine ⟨(J.shallow_D row).1,(J.shallow_D row).2,?_⟩
  intro e h
  rcases List.mem_append.mp h with core | extra
  · obtain ⟨⟨k|e,b⟩,_,rfl⟩ := List.mem_map.mp core <;> exact ⟨.var _,.var _⟩
  · split at extra
    · obtain ⟨⟨⟨p,q⟩,fact⟩,_,rfl⟩ := List.mem_map.mp extra
      change Extra n p q at fact
      change Flat (write J.field p) ∧ Flat (write J.field q)
      cases fact with
      | basic a =>
        cases a with
        | halves | split => exact ⟨.var _,flat_pair ..⟩
        | start | initial => exact ⟨.var _,.var _⟩
      | leaf => exact ⟨.var _,.var _⟩
      | grow | attach => exact ⟨.var _,flat_pair ..⟩
    · contradiction

end JCA.Tiling.Diagonal
