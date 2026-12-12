import JCA.Flow.CM
import JCA.PrimeCM
import JCA.RigidBits.Rules

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

namespace CM
open FixedAlias Turing Turing.Diagonal

/-- A single predicate of a ground binary tree. Neither the machine
    nor its alphabet occurs in its definition. -/
def accepts (t : TinyRigid.Bin) := TinyRigid.Query H k t

def encode (p : Program) (w : List Bool) :=
  word (PrimeCM.binary p.machine p.statesCover p.alphabet)
    (PrimeCM.input p.machine p.statesCover p.alphabet (p.word w))

theorem universal (p : Program) (w : List Bool) : accepts (encode p w) ↔ p.Accepts w :=
  (query ..).trans (PrimeCM.turing ..)

theorem second (p : Program) (w : List Bool) :
    Ask ((G,encode p w) :: fixed) ↔ p.Accepts w :=
  (halting ..).trans (PrimeCM.turing ..)

def runSelf (p : Program) := encode p p.encode

theorem self_iff (p : Program) : accepts (runSelf p) ↔ p.Self := universal p _

theorem no_decider : ¬ ∃ d : Decider, d.Decides runSelf accepts :=
  Diagonal.no_decider _ _ self_iff

theorem no_negative : ¬ ∃ r : Program, r.Recognizes runSelf (fun t => ¬ accepts t) :=
  Diagonal.no_complement _ _ self_iff

def bits (t : TinyRigid.Bin) := RigidBits.Rules.encode ((G,t) :: fixed)

theorem search (p : Program) (w : List Bool) :
    (∃ n, (RigidBits.Rules.seek (bits (encode p w)) n).isSome = true) ↔ p.Accepts w :=
  (RigidBits.Rules.search_iff _).trans ((RigidBits.Rules.encode_iff _).trans (second p w))

end CM

end JCA.Flow
