import JCA.Direct.Guarded
import JCA.Words.Guard
import JCA.Unary.GuardNumber
import JCA.Constants.Base

namespace JCA.Direct
open Words Monadic
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (symbols : List S) (is : List I) (D C : I → Constraint rank (Fin n))

/-- All systems use the original alphabet of unary symbols. The larger
    alphabet case needs just two distinct letters for its switches. -/
def many (a b : Letter rank) :=
  let ts := leaves rank symbols n
  Words.number (guardSystem a b (clauses U mono ts is D C) (guards ts is) (plain U mono is D C))

def single [Subsingleton (Letter rank)] (a : Letter rank) :=
  let ts := leaves rank symbols n
  Words.number (Unary.Guarded.reduce a (clauses U mono ts is D C) (guards ts is) (plain U mono is D C))

def sat [Subsingleton (Letter rank)] :=
  let ts := leaves rank symbols n
  Unary.Guarded.compile (clauses U mono ts is D C) (guards ts is) (plain U mono is D C)

variable (A : Alphabet rank) (all : ∀ s, s ∈ symbols) (cover : ∀ i, i ∈ is)
include A all cover

theorem prefix_many (a b : Letter rank) (ne : a ≠ b) :
    Solvable (many U mono symbols is D C a b) ↔ HasPrefixAnswer U D C :=
  (numbered_guard_iff a b ne _ _ _).trans (guarded_iff (listed all) cover A)

theorem plain_many (a b : Letter rank) (ne : a ≠ b) :
    Solvable (many (fun _ => False) mono symbols is D C a b) ↔ HasAnswer D C :=
  (prefix_many _ mono symbols is D C A all cover a b ne).trans (Constants.plain_iff A D C).symm

variable [Subsingleton (Letter rank)]

theorem prefix_single (a : Letter rank) :
    Solvable (single U mono symbols is D C a) ↔ HasPrefixAnswer U D C :=
  (Unary.Guarded.numbered_iff a _ _ _).trans (guarded_iff (listed all) cover A)

theorem plain_single (a : Letter rank) :
    Solvable (single (fun _ => False) mono symbols is D C a) ↔ HasAnswer D C :=
  (prefix_single _ mono symbols is D C A all cover a).trans (Constants.plain_iff A D C).symm

theorem prefix_sat :
    ThreeSAT.Sat (sat U mono symbols is D C) ↔ HasPrefixAnswer U D C :=
  (Unary.Guarded.compile_iff _ _ _).trans (guarded_iff (listed all) cover A)

theorem plain_sat :
    ThreeSAT.Sat (sat (fun _ => False) mono symbols is D C) ↔ HasAnswer D C :=
  (prefix_sat _ mono symbols is D C A all cover).trans (Constants.plain_iff A D C).symm

end JCA.Direct
