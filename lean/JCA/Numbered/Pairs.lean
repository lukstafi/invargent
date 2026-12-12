import JCA.Numbered.Question
import JCA.RationalWire.Search

namespace JCA.Numbered
open RationalWire RationalReplay
variable {S X Y H : Type} {r : S → Nat}

attribute [local instance] Programs.Fixed.sameSlot

def only {α : Type} (xs : List α) (h : xs.length = 1) :=
  xs.head (by intro e; simp [e] at h)

theorem singleton {α : Type} (xs : List α) (h : xs.length = 1) :
    [only xs h] = xs := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h
  rfl

abbrev Pair := Question Binary.Signature.arity
def bounded (q : Pair) := finite q.2

variable {I C : Type} [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : Chains.System I C X)

def first : Plain Binary.Signature.arity (M.augment.target none).Var where
  D b := only (M.compile.D b) (M.shape b).1
  C b := only (M.compile.C b) (M.shape b).2

def old : Pair := number M.compile.variables (first M)

theorem old_iff : bounded (old M) ↔ ∃ d, M.Solves d := by
  rw [old,bounded,finite_iff]
  simp only [finite,first,singleton]
  exact M.reduction

set_option synthInstance.maxSize 1024

def monitored : Pair := number (RationalWire.variables M) (smallest M)

theorem monitored_iff : rational (monitored M) ↔ ∃ d, M.Solves d :=
  (rational_iff _ _).trans (rational_binary M)

theorem unrestricted_iff : infinite (monitored M) ↔ ∃ d, M.Solves d :=
  (infinite_iff _ _).trans (infinite_binary M)

end JCA.Numbered
