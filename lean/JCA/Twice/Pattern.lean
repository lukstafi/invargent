import JCA.Twice.System

namespace JCA.Twice
open Words PairWords Pattern
open Groups (Port)
variable {A S : Type} {rank : S → Nat} {m k n : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

/-- The first condition is a plain JCA implication with its own
    active assignment. The second asks for one completion of P. -/
def Example {B : Type} (P : Wire n → Pattern rank B) :=
  ∃ (H : Type) (E : Constraint rank (Wire n ⊕ H)),
    Answers (fun _ : Unit => meet rank n) (fun _ => pins s b n) (projects E) ∧
    ∃ v, projects E v ∧ inst P v

inductive Address where
  | datum (i : Nat)
  | last (i : Nat)
  | marker (i j : Nat)
  | output (i j : Nat)
  deriving DecidableEq, Repr

def addr : Wire n → Address
  | .z i => .datum i.val
  | .rest i => .last i.val
  | .h i j => .marker i.val j.val
  | .y i j => .output i.val j.val

def port (i : Fin n) : Port i := ⟨n,Nat.lt_succ_of_lt (Groups.wide i)⟩

namespace Table
variable (t : Table A m k)

abbrev Piece (rank : S → Nat) := Pattern rank Address

def data (i : Fin m) (u : Nat) : Piece rank :=
  let a := base k i
  if u = extent m k then
    match t.literal i with
    | some w => lift (applyWord (Code.encode s b f w) (fixed s b a u))
    | none => hole (.output a.val u)
  else hole (.output a.val u)

def role (j : Fin k) (r : Fin 4) (u : Nat) : Piece rank :=
  let i := cell m j r
  if u = 1 then hole (.output (home t.gates j r).val i.val)
  else if u = 0 ∧ r = 1 then fields s.g (.marker (cell m j 0).val 0)
  else if u = 0 ∧ r = 2 then hole (.output (cell m j 0).val 0)
  else hole (.output i.val u)

def output (i : Group m k) (u : Nat) :=
  blocks (fun x => data s b f t x u) (fun j r => role s t j r u) i

def top (i : Group m k) (u : Nat) : Piece rank :=
  match desc t.gates i u with
  | none => fields s.g (.marker i.val u)
  | some a => lift (value s b a)

def pattern : Wire (extent m k) → Piece rank
  | .z i => hole (.datum i.val)
  | .rest i => hole (.last i.val)
  | .h i j => top s b t i j.val
  | .y i j => output s b f t i j.val

end Table
end JCA.Twice
