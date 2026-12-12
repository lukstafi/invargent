import JCA.BinaryCode.Correct
import JCA.BinaryCode.Apply.Bounds
import JCA.BinaryCode.Apply.Instance

namespace JCA.BinaryCode
open RationalTrees RationalReplay RationalWire
variable {X Q : Type} [DecidableEq X]
  (xs : Binary.Cover X) (qs : Binary.Cover Q)
  (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X))

theorem compile_iff (ok : Admissible p) :
    compile xs qs p C ↔ RationalWire.compile xs qs p C :=
  Code.correct (scheme xs) .atom rfl (RationalWire.roster xs qs).items (internals xs).items
    (RationalWire.roster xs qs).complete (internals xs).complete
    (opposite xs ok) (fun v w => separated v w ok)

end JCA.BinaryCode
