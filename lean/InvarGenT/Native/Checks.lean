import InvarGenT.Native.Math
import InvarGenT.Native.Explicit
import InvarGenT.Native.Trace
import InvarGenT.Native.MidpointRuns
import InvarGenT.Native.DotprodMust

namespace InvarGenT.Native.Guard
open Controls Formula

/-- Checking all instances can reject a scheme even on a safe client.
    A fixed good call cannot justify the old unrestricted contract. -/
theorem broad_rejected {check : Prop → Formula → Prop} (trust : Reliable check)
    (w : Nat) (n : Int) :
    ¬ Checked check plain empty ((program nonpos n).map (Config.mk (w+1) true).item) := by
  intro h
  cases checked_programs_are_typable trust h with
  | cons first _ => exact unrestricted_refused first

/-- The smallest signed input overflows. It evades the assertion
    because the wrapped answer is zero. -/
theorem minimum63 :
    let n : Int := -4611686018427387904
    wrap 62 (n+n) = 0 ∧ ¬ Fits 62 (n+n) ∧
    ¬ ∃ η, Path ⟨62,true⟩ (heap 62 n nonpos) calls (stage2 nonpos) answer η .reject := by
  dsimp
  rw [reaches_iff]
  decide

/-- At the next lower integer the new contract rejects the client,
    while the old contract leads to the failed assertion. -/
theorem adjacent63 :
    let cut : Int := -2305843009213693952
    Checked Valid plain empty [writtenItem 61 (limited 61),seedItem cut,answerItem] ∧
    Checked Valid plain empty ((program (limited 61) cut).map (Config.mk 62 true).item) ∧
    ¬ limited 61 (cut-1) ∧
    (∃ η, Path ⟨62,true⟩ (heap 62 (cut-1) nonpos) calls (stage2 nonpos) answer η .reject) := by
  dsimp
  rw [reaches_iff]
  exact ⟨explicit_checked (by unfold limited; decide),
    protected_accepts (w := 61) (by unfold limited; decide),by unfold limited; decide,by decide⟩

end InvarGenT.Native.Guard

namespace InvarGenT.Native.Midpoint

theorem same_endpoints :
    let k : Int := 2305843009213693952
    simple 62 k k = -k ∧ offset 62 k k = k ∧
    ¬ Safe 62 (k+1) (simple 62) ∧ Safe 62 (k+1) (offset 62) := by
  dsimp
  rw [search_iff (w := 61) (by decide) (by decide) (by decide)]
  exact ⟨by decide,by decide,by decide,offset_safe (by decide) (by decide) (by decide)⟩

end InvarGenT.Native.Midpoint

namespace InvarGenT.Native.Dotprod.Machine

theorem controls :
    (Safe 62 2 3 (progress 2) ∧ Executes 62 2 3 entry (run 2) (.num 0)) ∧
    (Visits 62 3 2 (run 3) (frame 3 2) (read 3) ∧ Fails 62 3 2 (frame 3 2) (read 3)) ∧
    ¬ ∃ v, Executes 62 3 2 entry (run 3) v := by
  refine ⟨⟨(safe_iff (by decide)).mpr (by decide),returns (by decide) (by decide) _⟩,
    short (by decide) (by decide) _, ?_⟩
  intro h
  exact (by decide : ¬ (3 : Nat) ≤ 2) ((returns_iff (by decide)).mp h)

end InvarGenT.Native.Dotprod.Machine
