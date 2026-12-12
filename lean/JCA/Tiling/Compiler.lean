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

private def enumerateInputs
    (canProbe : ∀ (k : Id (net n D)) (c : Ink (net n D)), Decidable ((net n D).permits k c))
    (canMap : ∀ (e : Link n) (a : B×B), Decidable ((net n D).allowed ((net n D).source e) a)) :
    Bounded (net n D).Input (inputBound n m tiles.items.length) := by
  letI decideProbe : DecidablePred (fun p : (Id (net n D) × Bool) × Ink (net n D) =>
      (net n D).permits p.1.1 p.2) := fun p => canProbe p.1.1 p.2
  letI decideMap : DecidablePred (fun p : (Link n × (B×B)) × Bool =>
      (net n D).allowed ((net n D).source p.1.1) p.1.2) := fun p => canMap p.1.1 p.1.2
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

/-- Only the tests for permitted colors and the transfers for permitted
    pairs are present. The bound charges for all candidate combinations. -/
noncomputable def inputList : Bounded (net n D).Input (inputBound n m tiles.items.length) := by
  classical
  exact enumerateInputs n D tiles (fun _ _ => inferInstance) (fun _ _ => inferInstance)

noncomputable def compile : (net n D).Index (Fact n D) where
  inputs := (inputList n D tiles).toCover
  outputs := (outputList n D).toCover
  facts := (factList n D).toCover
  inputEq := Classical.typeDecidableEq _
  outputEq := Classical.typeDecidableEq _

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

namespace JCA.Tiling

deriving instance DecidableEq for ArrayId, Color, Net.Input

namespace Torus

deriving instance DecidableEq for Carry, Request, Source, Target, Link

variable {m : Nat} {B : Type} (n : Nat) (D : Domino B m) (tiles : Binary.Cover B)
  [DecidableRel D.horizontal] [DecidableRel D.vertical]

def decideAllowed (s : Source n) (a : B × B) : Decidable ((net n D).allowed s a) := by
  cases s with
  | rotation => exact isTrue trivial
  | adjacent v => cases v <;> simp only [net,Domino.legal,Bool.false_eq_true,if_false,if_true] <;>
      infer_instance

def decidePermit (k : Id (net n D)) (c : Ink (net n D)) : Decidable ((net n D).permits k c) := by
  cases k <;> cases c <;> simp only [Net.permits] <;> try exact isFalse id
  · rename_i s _ a
    letI := decideAllowed n D s a
    infer_instance
  · infer_instance
  · rename_i e _ a
    letI := decideAllowed n D ((net n D).source e) a
    infer_instance

variable [DecidableEq B]

/-- Executable compiler when given decidable tiles and adjacency.
    Numbering searches the finite lists in prefix order. -/
def run : (net n D).Index (Fact n D) where
  inputs := (enumerateInputs n D tiles (decidePermit n D)
    (fun e => decideAllowed n D ((net n D).source e))).toCover
  outputs := (outputList n D).toCover
  facts := (factList n D).toCover
  inputEq := inferInstance
  outputEq := inferInstance

omit [DecidableRel D.horizontal] [DecidableRel D.vertical] [DecidableEq B] in
private theorem uniqueIndex
    (probe probe' : ∀ k c, Decidable ((net n D).permits k c))
    (move move' : ∀ e a, Decidable ((net n D).allowed ((net n D).source e) a))
    (i i' : DecidableEq (net n D).Input) (o o' : DecidableEq (net n D).Out) :
    Net.Index.mk (N := net n D) (F := Fact n D)
      (enumerateInputs n D tiles probe move).toCover (outputList n D).toCover
      (factList n D).toCover i o =
    Net.Index.mk (N := net n D) (F := Fact n D)
      (enumerateInputs n D tiles probe' move').toCover (outputList n D).toCover
      (factList n D).toCover i' o' := by
  cases Subsingleton.elim probe probe'
  cases Subsingleton.elim move move'
  cases Subsingleton.elim i i'
  cases Subsingleton.elim o o'
  rfl

theorem run_eq : run n D tiles = compile n D tiles := by
  unfold run compile inputList
  exact uniqueIndex n D tiles _ _ _ _ _ _ _ _

theorem run_iff :
    let J := run n D tiles
    HasPrefixAnswer J.U J.D J.C ↔ ∃ G, D.Tiled n G :=
  prefix_iff (run n D tiles)

end Torus
end JCA.Tiling
