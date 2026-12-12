import JCA.Words.Guard
import JCA.DAG.Scan

namespace JCA.GuardRun
open Words Normalize
variable {A X B : Type}

def width (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :=
  cs.flatten.length + cs.length + gs.length + guardSymbols gs + es.length + symbols es

def budget (w : Nat) := 12000 * (w+1)^2

def cost (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :=
  budget (width cs gs es)

theorem budget_mono {m n : Nat} (h : m ≤ n) : budget m ≤ budget n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _)

theorem budget_quadratic (l : Nat) : budget l ≤ budget 1 * (l+1)^2 :=
  Nat.mul_le_mul_right _ (by decide : 12000 ≤ budget 1)

theorem budget_degree (l : Nat) : budget l ≤ budget 1 * (l+1)^3 :=
  Nat.le_trans (budget_quadratic l)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))

abbrev Output (A : Type) := Σ n, System A (Fin n)

def pack [DecidableEq A] [DecidableEq X] [DecidableEq B]
    (a b : A) (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) : Output A :=
  ⟨_,Words.number (guardSystem a b cs gs es)⟩

end JCA.GuardRun
