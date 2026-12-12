import JCA.TwoVars.RuleTuring
import JCA.TwoRigid.RuleTuring
import JCA.TwoRigid.RuleSmaller

/- Trading variables for three copies of the parser increases the
   fixed part of the presentation. The input slope stays unchanged. -/
namespace JCA.TwoVars

/-- q control states, a stack symbols and m edges before colouring. -/
def overhead (q a m : Nat) :=
  let c := 5 + q + 3*a + m
  let s := 7 + 3*a + 2*m
  286 + 127*c + 244*s + 80*s^2 + 8*a

private theorem square (s : Nat) : (4 + 3*s)^2 = 16 + 24*s + 9*s^2 := by
  rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (3*s) 4,
    ← Nat.pow_two (3*s),Nat.mul_pow]
  omega

theorem stack_overhead (q a m n r : Nat) :
    stackSize q a m n r = TwoRigid.Log.size q a m (n+r) + overhead q a m + 10*r := by
  simp only [stackSize,TwoRigid.Log.size,overhead,square]
  omega

open Turing
variable {Q A : Type} [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A)

/-- Compare the two reductions on the same machine and input. The
    excess written size depends on the machine and its covers alone. -/
theorem two_vs_eight (w : List A) :
    (instanceOf M qs as w).writtenSize =
      (TwoRigid.instanceOf M qs as w).writtenSize +
      overhead (states qs as).items.length as.items.length (compile M qs as).length := by
  rw [instance_size,TwoRigid.written_size,size,TwoRigid.size,stack_overhead,states_length,
    edges_length]
  simp

theorem more_written (w : List A) :
    (TwoRigid.instanceOf M qs as w).writtenSize < (instanceOf M qs as w).writtenSize := by
  rw [two_vs_eight]
  simp only [overhead]
  omega

end JCA.TwoVars
