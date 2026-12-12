import Std

/- ICFP draft, lem:inv. An index includes the datatype name and all its
   parameters. A rule is a ground constructor instance whose guard holds.
   Its list contains the field indices on which the checker uses bounds. -/
namespace InvarGenT

variable {I : Type} (rule : I → List I → Prop)

/-- A value can have several indices. Unfolding it once supplies a legal
    constructor instance and values for its fields. No decrease is required. -/
def Unfolds {V : Type} (has : V → I → Prop) : Prop :=
  ∀ v i, has v i → ∃ fields, rule i fields ∧ ∀ j ∈ fields, ∃ w, has w j

/-- A solver may skip a bound. Each bound it adds must follow from the
    guard and the preceding round on the fields. Here facts r i is the
    conjunction of the round's bounds at i, including any retained ones. -/
structure Rounds (facts : Nat → I → Prop) : Prop where
  initial : ∀ i, facts 0 i
  step : ∀ r i fields, rule i fields → (∀ j ∈ fields, facts r j) → facts (r+1) i

theorem datatype_invariants {V : Type} {has : V → I → Prop} {facts : Nat → I → Prop}
    (values : Unfolds rule has) (checked : Rounds rule facts) (r : Nat) :
    ∀ v i, has v i → facts r i := by
  induction r with
  | zero => exact fun _ i _ => checked.initial i
  | succ r ih =>
    intro v i hv
    obtain ⟨fields, ctor, children⟩ := values v i hv
    apply checked.step r i fields ctor
    intro j hj
    obtain ⟨w, hw⟩ := children j hj
    exact ih w j hw

/- The candidate pool can use a different vocabulary for each family.
   A candidate on one family holds trivially on all other families. -/
def round (pool : (I → Prop) → Prop) : Nat → I → Prop
  | 0, _ => True
  | r+1, i => ∀ b, pool b →
      (∀ k fields, rule k fields → (∀ j ∈ fields, round pool r j) → b k) → b i

theorem exact_rounds (pool : (I → Prop) → Prop) : Rounds rule (round rule pool) where
  initial _ := trivial
  step _ i fields ctor prev _ _ proof := proof i fields ctor prev

namespace Examples

-- CheckerTest.invariant_cargo. Pack has a numeric guard. Load has none.
inductive Index where
  | packet (n : Int)
  | cargo (n : Int)

inductive makes : Index → List Index → Prop where
  | pack (n : Int) : 0 ≤ n → makes (.packet n) []
  | load (n : Int) : makes (.cargo n) [.packet n]

def packetBound : Index → Prop
  | .packet n => 0 ≤ n
  | .cargo _ => True

def cargoBound : Index → Prop
  | .packet _ => True
  | .cargo n => 0 ≤ n

def bounds (b : Index → Prop) := b = packetBound ∨ b = cargoBound

theorem cargo_needs_two_rounds :
    round makes bounds 1 (.cargo (-1)) ∧ ¬ round makes bounds 2 (.cargo (-1)) := by
  constructor
  · intro b _ h
    exact h _ _ (.load (-1)) (fun _ _ => trivial)
  · intro h
    have impossible : (0 : Int) ≤ -1 := by
      apply h cargoBound (Or.inr rfl)
      intro i fields ctor prev
      cases ctor with
      | pack => trivial
      | load n =>
        apply prev (.packet n) (by simp) packetBound (Or.inl rfl)
        intro k fs c _
        cases c with
        | pack _ guard => exact guard
        | load => trivial
    omega

-- Adding Owed : Cargo (-1) invalidates the bound in every round.
def extended (i : Index) (fields : List Index) : Prop :=
  makes i fields ∨ (i = .cargo (-1) ∧ fields = [])

theorem owed_survives (r : Nat) : round extended bounds r (.cargo (-1)) := by
  cases r with
  | zero => trivial
  | succ =>
    intro b _ proof
    exact proof _ [] (Or.inr ⟨rfl, rfl⟩) (by simp)

-- CheckerTest.invariant_tower. The sole Unit value denotes spiral = Step spiral.
inductive tower : Int → List Int → Prop where
  | floor : tower 0 []
  | step (n : Int) : tower (n+1) [n]

theorem spiral : Unfolds tower (fun (_ : Unit) (_ : Int) => True) := by
  intro _ n _
  refine ⟨[n-1], ?_, fun _ _ => ⟨(), trivial⟩⟩
  simpa using tower.step (n-1)

theorem no_nonnegative_tower {facts : Nat → Int → Prop} (checked : Rounds tower facts)
    (r : Nat) : ¬ ∀ n, facts r n → 0 ≤ n := by
  intro h
  have := h (-1) (datatype_invariants tower spiral checked r () (-1) trivial)
  omega

end Examples
end InvarGenT
