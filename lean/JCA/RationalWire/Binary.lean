import JCA.RationalWire.Write
import JCA.RationalTransfer.Transfer

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

open Binary Binary.Problem

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  [DecidableEq I] (E : R.Index)

theorem admissible : Admissible (RationalTransfer.pin E) :=
  ⟨RationalTransfer.heads E,RationalTransfer.hasAtom E,
    fun v w => RationalTransfer.distinct E v w⟩

def encoded :=
  compile E.coords E.slots (RationalTransfer.pin E) (RationalTransfer.conclusion E)

theorem binary (base : Ground L) (det : Detects (Coord H I)) (supply : Supplies (Coord H I)) :
    encoded E ↔ ∃ env, R.Solves env :=
  (reduction det supply (admissible E)).trans (RationalTransfer.transfer E base)

theorem finite_iff (base : Ground L) (det : Detects (Coord H I)) (supply : Supplies (Coord H I)) :
    encoded E ↔ HasAnswer E.D E.C :=
  (binary E base det supply).trans (E.reduction base).symm

end JCA.RationalWire
