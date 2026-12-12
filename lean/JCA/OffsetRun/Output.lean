import JCA.OffsetRun.Layout

namespace JCA.OffsetRun
open Offsets
variable {S A : Type} {rank : S → Nat} {n : Nat}

abbrev Row (rank : S → Nat) (n : Nat) := Constraint rank (Fin (width n))

/-- The second implication is an example. Its conclusion is empty. -/
structure Output (rank : S → Nat) where
  n : Nat
  premise : Row rank n
  conclusion : Row rank n
  exampleRow : Row rank n

namespace Output
variable (p : Output rank)
def D : Bool → Row rank p.n
  | false => p.premise
  | true => p.exampleRow

def C : Bool → Row rank p.n
  | false => p.conclusion
  | true => []

def Yes := HasAnswer p.D p.C
def size (alphabet : List S) := Direct.size alphabet [false,true] p.D p.C

end Output

def var (w : Wire n) : Pattern rank (Fin (width n)) := .hole (slot w)
def number (e : Eqn rank (Wire n)) := e.map var
def indexed (es : Clause rank n) : Row rank n := es.map number

@[simp] theorem indexed_append (es fs : Clause rank n) :
    indexed (es ++ fs) = indexed es ++ indexed fs := List.map_append

def convert (p : Problem rank) : Output rank :=
  ⟨p.n,indexed (p.d false),indexed (p.c false),indexed (p.d true)⟩

theorem convert_iff (a : Tree rank) (p : Problem rank) (h : p.c true = []) :
    (convert p).Yes ↔ p.Yes := by
  have d : (convert p).D = place slot ∘ p.d := by funext b; cases b <;> rfl
  have c : (convert p).C = place slot ∘ p.c := by
    funext b
    cases b
    · rfl
    · rw [Function.comp_apply,h]; rfl
  rw [Output.Yes,d,c]
  exact renumber a slot unique false listed LowerRun.covered p.d p.c

variable (s : Words.Signature rank)

def compile (es : Words.System A (Fin n)) := convert (Offsets.compile s es)

theorem reduction [Subsingleton A] (a : A) (mono : Monadic.Mono rank) (es : Words.System A (Fin n)) :
    (compile s es).Yes ↔ Words.Solvable es :=
  (convert_iff s.base (Offsets.compile s es) rfl).trans (Offsets.reduction s mono a es)

end JCA.OffsetRun
