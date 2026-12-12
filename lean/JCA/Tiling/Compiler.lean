import JCA.Tiling.Enumeration

namespace JCA.Tiling.Torus
open Binary (Cover)
open Bounded

variable {m : Nat} {B : Type} (n : Nat) (D : Domino B m) (tiles : Cover B)

def registers (n m : Nat) := shapes n m * (n+n+1) * 2
def checks (n m k : Nat) := shapes n m * 2 * pigments n k
def transfers (n k : Nat) := links n * (k*k) * 2
def inputBound (n m k : Nat) :=
  pigments n k + registers n m + checks n m k + transfers n k
def outputBound (n m : Nat) := (shapes n m + links n) * 2

theorem depth_le (i : Id (net n D)) : (net n D).depth i ≤ n+n := by
  cases i with
  | source s => cases s <;> simp [Net.depth,net]
  | target t => cases t <;> simp [Net.depth,net] <;> omega
  | privateCopy e => cases e <;> simp [Net.depth,net]

def regList :
    Bounded (((i : Id (net n D)) × Fin ((net n D).depth i + 1)) × Bool) (registers n m) :=
  ((shapeList n m).sigma (Z := fun i => Fin ((net n D).depth i+1))
    (fun i => (fin _).loosen (Nat.succ_le_succ (depth_le n D i)))).prod bits

def outputList :
    Bounded (Net.Out (net n D)) (outputBound n m) :=
  ((shapeList n m).sum (linkList n)).prod bits

/-- Only the tests for permitted colors and the transfers for permitted
    pairs are present. The bound charges for all candidate combinations. -/
noncomputable def inputList : Bounded (net n D).Input (inputBound n m tiles.items.length) := by
  classical
  let t := ofCover tiles
  let probes := (((shapeList n m).prod bits).prod (inkList n tiles)).restrict
    (fun p => (net n D).permits p.1.1 p.2)
  let moves := (((linkList n).prod (t.prod t)).prod bits).restrict
    (fun p => (net n D).allowed ((net n D).source p.1.1) p.1.2)
  exact (((((inkList n tiles).sum (regList n D)).sum probes).sum moves)).map
    (fun x => match x with
      | .inl (.inl (.inl c)) => .raw c
      | .inl (.inl (.inr (⟨i,r⟩,j))) => .reg i j r
      | .inl (.inr ⟨((i,j),c),h⟩) => .check i j c h
      | .inr ⟨((e,a),b),h⟩ => .transfer e a h b) (by
    intro x
    cases x with
    | raw c => exact ⟨.inl (.inl (.inl c)),rfl⟩
    | reg i j r => exact ⟨.inl (.inl (.inr (⟨i,r⟩,j))),rfl⟩
    | check i j c h => exact ⟨.inl (.inr ⟨((i,j),c),h⟩),rfl⟩
    | transfer e a h b => exact ⟨.inr ⟨((e,a),b),h⟩,rfl⟩)

noncomputable def compile : (net n D).Index (Fact n D) where
  inputs := (inputList n D tiles).toCover
  outputs := (outputList n D).toCover
  facts := (factList n D).toCover

/-- Count the quantified variables and all written equations. The three
    parameters are the bit width, the word length and the tile count. -/
theorem sizes :
    let J := compile n D tiles
    J.size ≤ inputBound n m tiles.items.length + outputBound n m ∧
    ∀ row, (J.D row).length ≤ inputBound n m tiles.items.length ∧
      (J.C row).length ≤ outputBound n m + equations n m := by
  intro J
  have inputs : J.inputs.items.length ≤ inputBound n m tiles.items.length :=
    (inputList n D tiles).limit
  have outputs : J.outputs.items.length ≤ outputBound n m := (outputList n D).limit
  have facts : J.facts.items.length ≤ equations n m := (factList n D).limit
  refine ⟨Nat.add_le_add inputs outputs,?_⟩
  intro row
  constructor
  · simpa only [Net.Index.D,List.length_map] using inputs
  · rw [Net.Index.C,List.length_append,List.length_map]
    apply Nat.add_le_add outputs
    cases row
    · exact Nat.zero_le _
    · simpa only [if_true,List.length_map] using facts

theorem compile_iff :
    let J := compile n D tiles
    HasPrefixAnswer J.U J.D J.C ↔ ∃ G, D.Tiled n G :=
  prefix_iff (compile n D tiles)

theorem compatible :
    let J := compile n D tiles
    ∃ g, ∀ row, Holds (J.D row) g :=
  (compile n D tiles).common_input (ranks n D)

end JCA.Tiling.Torus
