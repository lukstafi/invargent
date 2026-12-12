import JCA.Designated.FamilySearch

namespace JCA.Designated.Family.Controls
open Pattern Certificate

/-- Infinitely many constants. A solver that requires all letters
    cannot be applied to this signature. -/
def rank : Nat → Nat := fun _ => 0

def base : Tree rank := .node 0 Fin.elim0
def alphabet : Alphabet rank := ⟨base,0,1,by decide⟩
def packing : Packing rank := .unary (fun _ => Nat.le_succ _) ⟨0,rfl⟩

abbrev U : Mask 2 := fun i => i = 0
abbrev K : Mask 2 := fun i => i = 1
abbrev see : Comparison 2 := fun _ j => j = 0
abbrev priv : Mask 2 := fun _ => False

def letter (i : Nat) : Term rank 2 := node i Fin.elim0

def D : Bool → System rank 2
  | false => []
  | true => [⟨hole 0,letter 2⟩]

def C (i : Nat) : Bool → System rank 2
  | false => [⟨hole 1,hole 0⟩]
  | true => [⟨hole 1,letter i⟩]

theorem rows (b : Bool) : b ∈ [false,true] := by cases b <;> simp

theorem inputs (b : Bool) : InputOnly (retained U K) (D b) := by
  cases b <;> decide

theorem sat : ∃ g, ∀ i, Holds (D i) g := by
  obtain ⟨g,h⟩ := (Decision.unify_iff base (joined D [false,true])).mp (by decide)
  exact ⟨g,(holds_joined rows _).mp h⟩

/-- The unconditional equation forces the witness for k to be the
    input. The conditional equation adds no requirement when i = 2.
    The combined conclusion alone fails, so search has to generalize. -/
example : test U K (reflexive U) K .both [false,true] D (C 2) see priv base
    (joined (C 2) [false,true]) = false := by decide

set_option maxRecDepth 7000 in
example : HasLead U K (reflexive U) K .both D (C 2) see priv := by
  rw [← compatible_iff _ _ _ _ _ _ _ _ _ _ base packing alphabet rows inputs sat]
  decide

example : ¬ HasLead U K (reflexive U) K .both D (C 3) see priv := by
  rw [← compatible_iff _ _ _ _ _ _ _ _ _ _ base packing alphabet rows inputs sat]
  decide

end JCA.Designated.Family.Controls
