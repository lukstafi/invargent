import JCA.PairRun.Explicit

namespace JCA.PairRun.Fixed
open Words (Signature Letter System Solvable)

/-- The same three symbols suffice for every source alphabet. -/
inductive Symbol where
  | a | g | b
  deriving DecidableEq, Repr

def arity : Symbol → Nat
  | .a => 0
  | .g | .b => 1

def sig : Signature arity := ⟨.a,rfl,⟨.g,rfl⟩⟩
def other : Letter arity := ⟨.b,rfl⟩
def symbols : List Symbol := [.a,.g,.b]

theorem mono (x) : arity x ≤ 1 := by cases x <;> decide
theorem distinct : sig.g ≠ other := by decide
theorem listed (x) : x ∈ symbols := by cases x <;> simp [symbols]

theorem words {d m : Nat} (es : System (Fin d) (Fin m)) :
    let l := Direct.cells es + d
    let r := numbered sig other d es
    (r.result.Yes ↔ Solvable es) ∧ r.ticks ≤ budget 1 * (l+1)^3 ∧
      r.result.size symbols ≤ 3 + space 1 * (l+1)^5 :=
  measured_numbered sig other d distinct mono symbols es

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    (s : Signature rank) (b : Letter rank) (U : Fin n → Prop) [DecidablePred U]
    (source : Monadic.Mono rank) (alphabet : List S) (is : List I)
    (D C : I → Constraint rank (Fin n))

def execute := Eliminate.execute s b sig other U source alphabet is D C

def write := Flat.execute s b sig other U source mono alphabet is D C

variable (ne : s.g ≠ b) (all : ∀ x, x ∈ alphabet) (cover : ∀ i, i ∈ is)
include ne all cover

theorem prefix_reduction :
    let l := Direct.size alphabet is D C
    let out := execute s b U source alphabet is D C
    (out.1.Yes ↔ HasPrefixAnswer U D C) ∧
      out.2 ≤ Eliminate.workFactor*(l+1)^15 ∧
      out.1.size symbols ≤ 3 + Eliminate.spaceFactor*(l+1)^25 :=
  Eliminate.prefix_reduction s b sig other U source alphabet is D C ne distinct mono all cover symbols

theorem plain_reduction :
    let l := Direct.size alphabet is D C
    let out := execute s b (fun _ => False) source alphabet is D C
    (out.1.Yes ↔ HasAnswer D C) ∧
      out.2 ≤ Eliminate.workFactor*(l+1)^15 ∧
      out.1.size symbols ≤ 3 + Eliminate.spaceFactor*(l+1)^25 :=
  Eliminate.plain_reduction s b sig other source alphabet is D C ne distinct mono all cover symbols

theorem written_reduction :
    let l := Direct.size alphabet is D C
    let r := write s b U source alphabet is D C
    (r.result.decode.Yes ↔ HasPrefixAnswer U D C) ∧
      r.ticks ≤ Flat.fullFactor*(l+1)^25 ∧
      r.result.size symbols ≤ 3 + Eliminate.spaceFactor*(l+1)^25 :=
  Flat.prefix_reduction s b sig other U source mono alphabet is D C ne distinct all cover symbols

end JCA.PairRun.Fixed
