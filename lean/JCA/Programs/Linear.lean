import JCA.Programs.Word

namespace JCA.Programs.Fixed.Pin
open Binary BinaryJCA.OneConstant
open Chains (Data System)

variable {S I C X Y : Type}

private theorem label_size (k : Nat) : nodes (label k : Bin Y) = 4*k + 5 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [label,nodes,ih]; change _ + 3 + 1 = _; omega

private theorem wrap_size (t : Bin Y) (j n b : Nat) (h : j+n ≤ b) :
    nodes (wrap j n t) ≤ n*(4*b+12) + nodes t := by
  induction n generalizing j with
  | zero => simp [wrap]
  | succ n ih =>
    have := ih (j+1) (by omega)
    rw [wrap,makeMacro,nodes,label_size,Nat.succ_mul n]
    change _ + (3 + nodes (wrap (j+1) n t) + 1 + 1 + 1) + 1 ≤ _
    omega

def coefficient (L : Layout S) := L.m*(4*L.bound + 12) + 4*L.bound + 17

private theorem leaf_size (L : Layout S) (g : S) :
    nodes (suffix L 0 g [] : Bin Y) ≤ coefficient L := by
  rw [suffix,Nat.sub_zero]
  apply Nat.le_trans (wrap_size _ _ _ L.bound (by simpa using L.room))
  rw [makeMacro,nodes,label_size,coefficient]
  change _ + (_ + 1 + 1) ≤ _
  have := L.small g
  omega

private theorem fork_size (L : Layout S) (g : S) (l r : Bin Y) :
    nodes (suffix L 0 g [l,r]) ≤ coefficient L + nodes l + nodes r := by
  rw [suffix,Nat.sub_zero]
  apply Nat.le_trans (wrap_size _ _ _ L.bound (by simpa using L.room))
  rw [makeMacro,nodes,label_size,coefficient]
  have := L.small g
  change _ + (_ + (3 + nodes l + 1 + (3 + nodes r + 1 + 1 + 1) + 1) + 1) ≤ _
  omega

def size : Data C → Nat
  | .leaf _ => 1
  | .fork l r => size l + size r + 1

variable [DecidableEq I] [DecidableEq C] (M : System I C X)

/-- One fixed overhead per input node, counting every occurrence in
    the written tree. No sharing is assumed. -/
theorem linear (w : Data C) :
    nodes (word M w) ≤ size w * coefficient M.augment.alphabet := by
  induction w with
  | leaf c =>
    rw [word_leaf,size,Nat.one_mul]
    exact leaf_size _ _
  | fork l r hl hr =>
    rw [word_fork,size,Nat.succ_mul,Nat.add_mul]
    apply Nat.le_trans (fork_size _ _ _ _)
    omega

end JCA.Programs.Fixed.Pin
