import InvarGenT.Shared.Countermodel

namespace InvarGenT.Runtime.Shared.Service
variable (s : Service)

/-- The test excludes any failure under any implementation respecting
    the declared interface. Partial primitives need not return. -/
def Safe :=
  ∀ {V : Type} {ext : External} {h : Heap V} {calls : Calls V} {δ η e},
    Contract weak ext h calls → Models (Has weak ext h) δ s.globals →
    Reaches h calls δ s.client η e → ¬Failure ext weak h calls η e

theorem sound (deriv : Derives weak s.globals s.client (.int 0)) : s.Safe := by
  intro _ _ _ _ _ _ _ contract env path
  exact Shared.safe (fun _ _ _ => trivial) contract env deriv path

theorem necessary (ok : s.Safe) : s.criterion := by
  constructor
  · apply Classical.byContradiction
    intro empty
    have contract := s.contract 0 (fun k p => (empty ⟨k,p⟩).elim)
    exact ok contract (s.models 0) (.next .here (.direct .rhs)) (s.uncallable 0 empty)
  · intro z valid
    apply Classical.byContradiction
    intro bad
    obtain ⟨_,_,path,fail⟩ := s.fails z bad
    exact ok (s.contract z valid) (s.models z) path fail

theorem exact_test :
    s.Safe ↔ s.criterion := ⟨s.necessary, fun h => s.sound (s.sufficient weak h)⟩

theorem complete :
    Derives weak s.globals s.client (.int 0) ↔ s.Safe :=
  ⟨s.sound,fun h => s.sufficient _ (s.necessary h)⟩

theorem test_iff_hindsight :
    s.Safe ↔ (∃ k, s.pre k) ∧ ∀ z, ∃ k, s.pre k ∧ (s.post k z → z = 0) :=
  s.exact_test.trans s.hindsight

end InvarGenT.Runtime.Shared.Service
