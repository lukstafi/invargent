import JCA.Tandem.Gates
import JCA.LowerRun.Fixed
import JCA.Direct.Polynomial

namespace JCA.Tandem
open Words Normalize
variable {S X : Type} {rank : S → Nat} {m k : Nat}

/-- A single implication and a required example. The number of
    slots determines the prefix and the first two constraints. -/
structure Packet (rank : S → Nat) where
  n : Nat
  left : Constraint rank (Place n)
  right : Constraint rank (Place n)
  sample : Constraint rank (Place n)

namespace Packet
variable (p : Packet rank)

def pre : Bool → Constraint rank (Place p.n)
  | false => p.left
  | true => p.sample

def post : Bool → Constraint rank (Place p.n)
  | false => p.right
  | true => []

def Yes := HasPrefixAnswer input p.pre p.post

def size (symbols : List S) := Direct.size symbols [false,true] p.pre p.post

end Packet

variable (s : Signature rank)

def packet (e : Constraint rank (Place k)) : Packet rank :=
  ⟨k,demand rank k,result s k,e⟩

theorem packet_iff (e : Constraint rank (Place k)) :
    (packet s e).Yes ↔ HasPrefixAnswer input (D e) (C s k) := by
  have a : (packet s e).pre = D e := funext fun b => by cases b <;> rfl
  have b : (packet s e).post = C s k := funext fun t => by cases t <;> rfl
  unfold Packet.Yes
  rw [a,b]

def build (ls : List (Gate (Letter rank) (Fin m))) := packet s (row s ls.get)

theorem build_iff (mono : Monadic.Mono rank) (ls : List (Gate (Letter rank) (Fin m))) :
    (build s ls).Yes ↔ Gate.Feasible ls := (packet_iff ..).trans (gates_iff s mono ls)

def program (m : Nat) (gs : List (Gate (Letter rank) (Fin m ⊕ Nat))) :=
  gs.map (LowerRun.rename (LowerRun.offset m gs.length))

def compile (es : System (Letter rank) (Fin m)) := build s (program m (emit 0 es))

variable (mono : Monadic.Mono rank)
include mono

theorem reduction (es : System (Letter rank) (Fin m)) :
    (compile s es).Yes ↔ Solvable es :=
  (build_iff s mono _).trans ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans
    (normalize es))

theorem arbitrary [DecidableEq X] (es : System (Letter rank) X) :
    (compile s (number es)).Yes ↔ Solvable es :=
  (reduction s mono _).trans (number_iff es)

end JCA.Tandem
