import JCA.RationalWire.Source
import JCA.RationalWire.Pack
import JCA.RationalTrees.Sound
import JCA.RationalTrees.Complete

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

theorem detects (X : Type) : Detects X :=
  fun h k => RationalTrees.sound h k

theorem supplies (X : Type) : Supplies X :=
  fun h => RationalTrees.complete h

def alphabet (X : Type) : Alphabet (arity (X := X)) := ⟨.atom,rfl,.fork,rfl⟩

def plain (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X)) :=
  (alphabet X).plain (roster xs qs).items (assignment (p false) false) (assignment (p true) true)
    (output xs false (C false)) (output xs true (C true))

theorem plain_iff (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X)) :
    (plain xs qs p C).Yes ↔ compile xs qs p C :=
  (alphabet X).valid _ _ _ _ _

open Binary Binary.Problem

section
variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  [DecidableEq I] (E : R.Index)

def guarded := plain E.coords E.slots (RationalTransfer.pin E) (RationalTransfer.conclusion E)

theorem guarded_iff (base : Ground L) : (guarded E).Yes ↔ HasAnswer E.D E.C :=
  (plain_iff ..).trans (finite_iff E base (detects _) (supplies _))

end

variable {I C : Type} [DecidableEq I] [DecidableEq C] (M : Chains.System I C X)

def target := guarded M.compile

/-- A common ground substitution modulo the given sets of ground
    equations exists exactly when two ordinary implications admit a
    projected equational answer over rational trees. Each premise
    and each conclusion is a single equation. -/
theorem reduction_sreu : (target M).Yes ↔ ∃ env, M.Solves env :=
  (guarded_iff M.compile (Chains.atom none M.base)).trans M.reduction

theorem reduction_lists : source M ↔ ∃ env, M.Solves env :=
  source_iff M (detects _) (supplies _)

end JCA.RationalWire
