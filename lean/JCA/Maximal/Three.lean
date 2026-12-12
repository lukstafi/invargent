import JCA.Maximal.Example

namespace JCA.Maximal.Example

def same (p q : Triple Nat) := covers a p q && covers a q p
def includes (ps qs : List (Triple Nat)) := qs.all fun q => ps.any (same q)

theorem includes_iff (ps qs : List (Triple Nat)) :
    includes ps qs = true ↔ ∀ q ∈ qs, ∃ p ∈ ps, inst p = inst q := by
  have equiv (p q : Triple Nat) : same q p = true ↔ inst p = inst q := by
    rw [same,Bool.and_eq_true,covers_iff alphabet,covers_iff alphabet]
    exact ⟨fun h => h.2.eq h.1,fun e => by rw [e]; exact ⟨.refl _,.refl _⟩⟩
  simp only [includes,List.all_eq_true,List.any_eq_true,equiv]

def predicted := [first,second,third]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem computed :
    result.length = 3 ∧ includes result predicted ∧ includes predicted result := by
  decide +kernel

theorem success : Admissible U D C (inst seed) :=
  (accepts_iff U rows D C alphabet all _).mp (by decide)

/-- Exactly three global maxima cover this seed in the two-implication
    instance of Example 4.3. Equality is equality of public projections. -/
theorem three (R : Public rank 3) :
    IsMax U D C R ∧ Above R (inst seed) ↔
      R = inst first ∨ R = inst second ∨ R = inst third := by
  have h := patterns_basis U rows D C a seed alphabet all
  have one := (includes_iff ..).mp computed.2.1
  have two := (includes_iff ..).mp computed.2.2
  have eq : (∃ p ∈ predicted, inst p = R) ↔
      R = inst first ∨ R = inst second ∨ R = inst third := by
    simp [predicted,eq_comm]
  rw [← h.exact_list,← eq]
  constructor
  · rintro ⟨p,m,rfl⟩; exact two p m
  · rintro ⟨p,m,rfl⟩; exact one p m

end JCA.Maximal.Example
