import JCA.Unary.Collapse
import JCA.Unary.GuardTest

namespace JCA.Unary.Links
open CNF Binary
variable {A X B : Type}

/-- The only two forms of a link endpoint are a direct input or zero. -/
def signal : Expr A X → Nat → Wire A X
  | [.inr x], i => .input x i
  | _, _ => .fixed false

def readSide (W : Nat) (u : Guarded.Node A X B → Bool) (w : Expr A X) :=
  number W (fun i => Guarded.values u (signal w i))

theorem read_sound {u : Guarded.Node A X B → Bool} {w : Expr A X}
    (h : SimpleSide w) (literals : ∀ b, Guarded.values u (.fixed b) = b) (W : Nat) :
    readSide W u w = length (recover W (Guarded.values u)) w := by
  rcases h with rfl | ⟨x,rfl⟩
  · simp only [readSide,signal,literals,number_false,length]
  · rfl

theorem read_complete {v : B → Bool} {k : X → Nat} {w : Expr A X} {W : Nat}
    (h : SimpleSide w) (fits : ∀ x, k x < 2 ^ W) :
    readSide W (Guarded.extend v k) w = length k w := by
  rcases h with rfl | ⟨x,rfl⟩
  · exact number_false W
  · exact number_digits (fits x)

def test (W : Nat) (g : Words.Guard A X B) : Words.ThreeSAT.Formula (Guarded.Node A X B) :=
  perBit W fun i => Guarded.equalIf (.flag g.cond.1,g.cond.2)
    (.arith (signal g.lhs i)) (.arith (signal g.rhs i))

theorem test_iff (u : Guarded.Node A X B → Bool) (W : Nat) (g : Words.Guard A X B) :
    Models u (test W g) ↔
      (Guarded.flags u g.cond.1 = g.cond.2 → readSide W u g.lhs = readSide W u g.rhs) := by
  simp only [test,indexed,Guarded.equalIf_iff,readSide,read_iff]
  exact ⟨fun h eq i hi => h i hi eq,fun h i hi eq => h eq i hi⟩

theorem tests_size (W : Nat) (gs : Guarded.GuardList A X B) :
    (gs.flatMap (test W)).length = 2 * W * gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.flatMap_cons,List.length_append,test,
      perBit_size W _ (size := 2) (by intro; rfl),ih,List.length_cons,
      Nat.mul_succ (2 * W),Nat.add_comm]

end JCA.Unary.Links
