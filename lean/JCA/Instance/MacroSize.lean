import JCA.Instance.Graph

namespace JCA.Binary.Graph
open BinaryJCA.OneConstant JCA.BinaryMarker

variable {V S : Type} (base : List (Bin V))

@[simp] theorem atom_cost : cost base .a = 1 := rfl
@[simp] theorem hole_cost (v : V) : cost base (.hole v) = 1 := rfl

theorem generator_cost : cost base generator ≤ 3 := by
  simpa [generator] using fork_le base .a .a

theorem label_cost (k : Nat) : cost base (label k) ≤ 4*k + 5 := by
  have h := generator_cost base
  induction k with
  | zero =>
    rw [label]
    have := fork_le base .a generator
    rw [atom_cost] at this
    omega
  | succ n ih =>
    rw [label]
    have := fork_le base (label n) generator
    omega

theorem pack_cost (xs : List (Bin V)) (d : Nat)
    (bound : ∀ x ∈ xs, (extra base x).length ≤ d) :
    cost base (pack xs) ≤ 1 + xs.length * (d+5) := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    have left : cost base (.fork generator x) ≤ d + 4 := by
      rw [cost_fork]
      have := Nat.le_trans (extra_le base _) (generator_cost base)
      have := bound x (.head _)
      omega
    rw [pack, List.length_cons, Nat.succ_mul]
    have := fork_le base (.fork generator x) (pack xs)
    have := ih (fun y h => bound y (.tail _ h))
    omega

theorem macro_cost (k : Nat) (xs : List (Bin V)) :
    cost base (makeMacro k xs) ≤ 4*k + 6 + cost base (pack xs) := by
  have := label_cost base k
  have := fork_le base (label k) (pack xs)
  unfold makeMacro
  omega

theorem wrap_cost (j m n : Nat) (h : j+m ≤ n) (t : Bin V) :
    cost base (wrap j m t) ≤ m*(4*n+12) + cost base t := by
  induction m generalizing j with
  | zero => simp [wrap]
  | succ m ih =>
    let u := wrap (j+1) m t
    have hu : cost base u ≤ m*(4*n+12) + cost base t := ih _ (by omega)
    have p := pack_cost base [u] (cost base u) (by simpa using extra_le base u)
    have a := macro_cost base j [u]
    change cost base (makeMacro j [u]) ≤ _
    rw [Nat.succ_mul]
    simp only [List.length_cons,List.length_nil,Nat.one_mul] at p
    omega

/-- One copy of a source node, including all wrappers, its tag and
    argument list. The children are shared roots or single leaves. -/
def nodeBound (n : Nat) := n*(4*n+12) + 10*n + 19

theorem suffix_cost (L : Layout S) {n j : Nat} (bound : L.bound ≤ n) (start : j ≤ L.m)
    (g : S) (xs : List (Bin V)) (width : xs.length ≤ n + 2)
    (args : ∀ x ∈ xs, (extra base x).length ≤ 1) :
    cost base (suffix L j g xs) ≤ nodeBound n := by
  have tag := L.small g
  have m := L.room
  have size := wrap_cost base j (L.m-j) n (by omega) (makeMacro (L.tag g) xs)
  have := Nat.mul_le_mul_right (4*n+12) (show L.m-j ≤ n by omega)
  have := pack_cost base xs 1 args
  have := macro_cost base (L.tag g) xs
  unfold suffix nodeBound
  omega

theorem mark_cost (tag payload : Bin V) :
    cost base (mark tag payload) ≤ cost base tag + cost base payload + 7 := by
  have := fork_le base tag payload
  have := fork_le base generator (.fork tag payload)
  have := fork_le base .a (.fork generator (.fork tag payload))
  have := atom_cost base
  have := generator_cost base
  unfold mark
  omega

theorem patch_cost (k : Nat) (t u : Bin V) :
    cost base (patched k [t] u) ≤ 4*k+15 + cost base t + cost base u := by
  have h : cost base (spineTag k) ≤ 4*k+5 := by
    cases k with
    | zero => simp [spineTag]
    | succ k =>
      rw [spineTag]
      have := label_cost base k
      omega
  have p := pack_cost base [t] (cost base t) (by simpa using extra_le base t)
  simp only [List.length_cons,List.length_nil,Nat.one_mul] at p
  have := atom_cost base
  have := fork_le base u .a
  have := fork_le base (spineTag k) (.fork u .a)
  have := fork_le base (.fork (spineTag k) (.fork u .a)) (pack [t])
  unfold patched
  omega

theorem lift_cost (t : Raw) : cost base (constTree t) ≤ nodes t := by
  unfold constTree
  induction t with
  | a | b => exact Nat.le_refl _
  | hole x => exact x.elim
  | fork l r ih jh =>
    rw [BinaryJCA.Tree.sub, nodes]
    exact Nat.le_trans (fork_le _ _ _) (Nat.succ_le_succ (Nat.add_le_add ih jh))

end JCA.Binary.Graph
