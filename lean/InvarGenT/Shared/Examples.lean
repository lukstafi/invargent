import InvarGenT.Shared.Decision
import InvarGenT.Shared.Limits

namespace InvarGenT.Runtime.Shared.ContractSpec
open Indexed Symbolic.SortModel

def key : Indexed.Num := .var 0
def small := Term.app (M := integers) Op.min
def large := Term.app (M := integers) Op.max
def add := Term.app (M := integers) Op.add
def twice (n : Indexed.Num) := add n n

def segment : ContractSpec where
  requirement := [.le (num 1) (large key (.app Op.sub (num 0) key))]
  guarantee := [.le (small (num 0) key) observed,.le observed (large (num 0) key)]

def ray : ContractSpec where
  requirement := [.le (num 1) key]
  guarantee := [.le (small key (num 0)) observed,.le (small key (twice observed)) observed]

theorem segment_eq : segment.service = Service.segment := by
  unfold service Service.segment
  congr 1
  · funext k
    apply propext
    simp [allHold,segment]
    change (1 : Int) ≤ max k (0-k) ↔ k ≠ 0
    omega
  · funext k z
    apply propext
    simp [allHold,segment]
    rfl

theorem ray_eq : ray.service = Service.ray := by
  unfold service Service.ray
  congr 1
  · funext k
    apply propext
    simp [allHold,ray]
    change (1 : Int) ≤ k ↔ 0 < k
    omega
  · funext k z
    apply propext
    simp [allHold,ray]
    change (min k 0 ≤ z ∧ min k (z+z) ≤ z) ↔ z = 0 ∨ k ≤ z
    omega

def counterKey := large (num 1) (add observed (num 1))

theorem unbounded : Indexed.run Linear.piecewise 0 (ray.challenge counterKey) := by decide

theorem rejects_bad_challenge : Indexed.run Linear.piecewise 0
    (segment.challenge (large (num (-1)) (small (num 1) observed))) = false := by decide

end InvarGenT.Runtime.Shared.ContractSpec

namespace InvarGenT.Runtime.Shared.ContractSpec
open Linear.Presburger

theorem segment_verdicts : verify 0 segment.single = false ∧ verify 0 segment.shared := by
  rw [Bool.eq_false_iff,Ne,segment.original_decision (by decide),segment.shared_decision (by decide),
    segment_eq]
  exact ⟨Service.no_single _ _,Service.strict.1⟩

theorem ray_verdict : verify 0 ray.shared :=
  (ray.derive_decision (by decide) 0).mpr
    (ray.checked_challenge Linear.piecewise_trusted unbounded)

end InvarGenT.Runtime.Shared.ContractSpec
