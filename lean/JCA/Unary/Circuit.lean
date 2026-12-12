import JCA.Unary.Gates
import JCA.Unary.Lengths

namespace JCA.Unary.CNF
open JCA.Words.ThreeSAT Binary
variable {A X : Type}

/-- Suffixes name partial sums. Repeated suffixes share wires. -/
inductive Wire (A X : Type) where
  | fixed (b : Bool)
  | input (x : X) (i : Nat)
  | out (z : A ⊕ X) (t : Expr A X) (i : Nat)
  | carry (z : A ⊕ X) (t : Expr A X) (i : Nat)
  | prop (z : A ⊕ X) (t : Expr A X) (i : Nat)
  | gen (z : A ⊕ X) (t : Expr A X) (i : Nat)
  | relay (z : A ⊕ X) (t : Expr A X) (i : Nat)
  deriving DecidableEq

def atomBit : (A ⊕ X) → Nat → Wire A X
  | .inl _, i => .fixed (digits 1 i)
  | .inr x, i => .input x i

def sumBit : Expr A X → Nat → Wire A X
  | [], _ => .fixed false
  | z :: t, i => .out z t i

def addBit (z : A ⊕ X) (t : Expr A X) (i : Nat) : Formula (Wire A X) :=
  stage (atomBit z i) (sumBit t i) (.carry z t i) (.prop z t i) (.gen z t i)
    (.relay z t i) (.out z t i) (.carry z t (i+1))

def adder (W : Nat) (z : A ⊕ X) (t : Expr A X) : Formula (Wire A X) :=
  pin (.carry z t 0) false ++ perBit W (addBit z t) ++ pin (.carry z t W) false

def emitWord (W : Nat) : Expr A X → Formula (Wire A X)
  | [] => []
  | z :: t => adder W z t ++ emitWord W t

def test (W : Nat) (p : Expr A X × Expr A X) : Formula (Wire A X) :=
  emitWord W p.1 ++ emitWord W p.2 ++
    perBit W (fun i => equal (sumBit p.1 i) (sumBit p.2 i))

/-- B bits suffice for each unknown. Reserve a further B+1 for sums. -/
def width (B : Nat) := 2 * B + 1

def generate (s : System A X) : Formula (Wire A X) :=
  pin (.fixed false) false ++ pin (.fixed true) true ++
    s.flatMap (test (width (symbols s).length))

theorem generated (v : Wire A X → Bool) (s : System A X) :
    Models v (generate s) ↔
      (∀ b, v (.fixed b) = b) ∧ ∀ p ∈ s, Models v (test (width (symbols s).length) p) := by
  simp only [generate,combined,pinned]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h⟩
    refine ⟨by rintro (_|_) <;> assumption,fun p m c n => ?_⟩
    exact h c (List.mem_flatMap.mpr ⟨_,m,n⟩)
  · rintro ⟨f,h⟩
    refine ⟨⟨f _,f _⟩,fun c m => ?_⟩
    obtain ⟨p,n,b⟩ := List.mem_flatMap.mp m
    exact h _ n _ b

theorem adder_size (W : Nat) (z : A ⊕ X) (t : Expr A X) :
    (adder W z t).length = 20 * W + 2 := by
  rw [adder,List.length_append,List.length_append,perBit_size W _ (size := 20) (by intro; rfl)]
  simp [pin]
  omega

theorem emit_size (W : Nat) (w : Expr A X) :
    (emitWord W w).length = (20 * W + 2) * w.length := by
  induction w with
  | nil => simp [emitWord]
  | cons z t ih =>
    rw [emitWord,List.length_append,adder_size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem tests_size (W : Nat) (s : System A X) :
    (s.flatMap (test W)).length = (20 * W + 2) * (symbols s).length + 2 * W * s.length := by
  induction s with
  | nil => simp [symbols]
  | cons p s ih =>
    rw [List.flatMap_cons,List.length_append,ih,test,List.length_append,List.length_append,
      emit_size,emit_size,perBit_size W _ (size := 2) (by intro; rfl)]
    rw [show symbols (p :: s) = p.1 ++ p.2 ++ symbols s from List.flatMap_cons,
      List.length_cons,List.length_append,List.length_append,Nat.mul_add,Nat.mul_add,Nat.mul_succ]
    omega

/-- Exact clause count with B letter/unknown occurrences and m equations.
    The number of clauses grows quadratically in B+m. -/
def clauseCount (B m : Nat) := 2 + (20 * width B + 2) * B + 2 * width B * m

theorem generate_size (s : System A X) :
    (generate s).length = clauseCount (symbols s).length s.length := by
  rw [generate,List.length_append,tests_size,clauseCount,← Nat.add_assoc]
  rfl

end JCA.Unary.CNF
