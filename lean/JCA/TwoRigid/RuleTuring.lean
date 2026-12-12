import JCA.TwoRigid.RuleStacks
import JCA.TwoRigid.Halting
import JCA.Turing.Size

/- Turn the stack counts into counts for the halting instances. -/
namespace JCA.TwoRigid
open Chains Turing

/-- State and alphabet enumeration lengths q and a, the number d of
    defined transitions counted with multiplicity, and input length n. -/
def size (q a d n : Nat) :=
  Log.size (3 + q * (2 + a * 2)) a (2 * (a + 1) + q * (3 * a + 2) + d) n

def bound (q a n : Nat) := size q a (q * a) n

private theorem size_mono (q a d e n : Nat) (h : d ≤ e) :
    size q a d n ≤ size q a e n := by
  have mono (q' m k : Nat) (hk : m ≤ k) : Log.size q' a m n ≤ Log.size q' a k n := by
    have pow := Nat.pow_le_pow_left
      (show 7 + 3*a + 2*m ≤ 7 + 3*a + 2*k by omega) 2
    simp only [Log.size]
    omega
  exact mono _ _ _ (Nat.add_le_add_left h _)

variable {Q A : Type} [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A)

theorem written_size (w : List A) :
    (instanceOf M qs as w).writtenSize =
      size qs.items.length as.items.length (entries M as qs.items) w.length := by
  rw [instanceOf,Log.written_size,states_length,edges_length]
  simp [size,Log.cells,start,goal]

theorem written_bound (w : List A) :
    (instanceOf M qs as w).writtenSize ≤ bound qs.items.length as.items.length w.length := by
  rw [written_size]
  exact size_mono _ _ _ _ _ (entries_bound M as _)

/-- Fixing the machine leaves exactly two new nodes per input symbol. -/
theorem input_cost (w : List A) :
    (instanceOf M qs as w).writtenSize =
      (instanceOf M qs as []).writtenSize + 2 * w.length := by
  rw [written_size,written_size,List.length_nil]
  simp only [size,Log.size]
  omega

theorem rhs_true_nodes (w : List A) :
    ((instanceOf M qs as w).rhs true).nodes = 43 + 2 * w.length := by
  rw [instanceOf,Log.system,Spec.rhs_true_nodes,Log.record_nodes]
  simp [Log.cells,start]
  omega

end JCA.TwoRigid
