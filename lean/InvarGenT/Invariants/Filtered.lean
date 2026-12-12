import InvarGenT.Invariants.Nested

namespace InvarGenT.Invariants.Examples
open Formula Runtime.Retry

def witnessOnly := [Test.le (.const 0) (.var 0)]

def usesNeed := Block.bind 2 (guarded witnessOnly) fn done

theorem witness_only_iff (gate : Gate) :
    accepts gate usesNeed ↔ gate Scope.empty (guarded witnessOnly) = true := by
  have valid (w u : Val) : admitted witnessOnly w u ↔ 0 ≤ num w 0 := by
    simp [admitted, Spec.admits, guarded, witnessOnly, Test.holds, Index.eval]
    rfl
  rw [accepts, ideal_iff, usesNeed, Block.holds_bind]
  constructor
  · rintro ⟨_, w, proof, ⟨u, live⟩, _⟩
    have neg := proof (valuation (-1)) ((valid w _).mpr ((valid w u).mp live))
    exact ((forward_iff _ _ _ _ rfl).mp neg).resolve_right (by
      change ¬ (0 : Int) ≤ -1
      decide)
  · intro ok
    refine ⟨fn_value, valuation 0, ?_, ⟨valuation 0, (valid _ _).mpr (by decide)⟩, done_ok rfl⟩
    intro u _
    exact (forward_iff _ _ _ _ rfl).mpr (.inl ok)

/-- The free k occurs only in 0 ≤ k. Inhabitation guarantees the test
    succeeds, so it cannot hide any input n. Rejecting all guards with
    witnesses would make this use of need fail at n = −1. -/
theorem witness_only :
    accepts Scope.allow usesNeed ∧ ¬ accepts Scope.guardAware usesNeed ∧
    accepts Scope.filtered usesNeed := by
  rw [witness_only_iff, witness_only_iff, witness_only_iff]
  decide

theorem filtered_control :
    ¬ accepts Scope.filtered direct ∧
    ¬ accepts Scope.filtered inherited ∧
    accepts Scope.filtered quantified ∧
    ¬ accepts Scope.filtered (guardBlock correlated) ∧
    accepts Scope.filtered (guardBlock (fixed (-1))) := by
  rw [direct_iff, inherited_iff, quantified_iff, guardBlock_iff, guardBlock_iff]
  refine ⟨by decide, by decide, by decide, ?_, rfl, ?_⟩
  · rintro ⟨ok,_⟩
    contradiction
  · exact ((guardBlock_iff Scope.allow _).mp ((fixed_iff _).mpr (by decide))).2

end InvarGenT.Invariants.Examples
