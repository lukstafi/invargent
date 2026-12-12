import JCA.BitPins.Size

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names names_size constant_sum)
variable {S : Type} {rank : S → Nat} (M : Markers rank) (R : Instance)

namespace Markers

/-- Continue down the first child only. Other children are nullary
    leaves, so branching costs just the arity at each step. -/
def spine : Nat → Tree rank
  | 0 => M.base
  | n+1 => .node M.b fun i => if i.val = 0 then spine n else M.base

private theorem children (k : Nat) (h : 0 < k) (n : Nat) :
    (List.ofFn (fun i : Fin k => if i.val = 0 then n else 1)).sum + 1 = n + k := by
  cases k with
  | zero => contradiction
  | succ k =>
    rw [List.ofFn_succ,List.sum_cons]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, ones]
    omega

variable (pos : 0 < rank M.b)
include pos

theorem spine_nodes (n : Nat) : (M.spine n).nodes = 1 + n * rank M.b := by
  induction n with
  | zero => simp [spine,base_nodes]
  | succ n ih =>
    rw [spine,Tree.nodes]
    have eq (i : Fin (rank M.b)) :
        (if i.val = 0 then M.spine n else M.base).nodes =
          (if i.val = 0 then (M.spine n).nodes else 1) := by
      split
      · rfl
      · exact base_nodes M
    simp only [eq]
    have h := children _ pos (M.spine n).nodes
    rw [Nat.succ_mul,←Nat.add_assoc,←ih]
    omega

theorem spine_injective {i j : Nat} (e : M.spine i = M.spine j) : i = j := by
  have h := congrArg Tree.nodes e
  rw [M.spine_nodes pos, M.spine_nodes pos] at h
  exact Nat.eq_of_mul_eq_mul_right pos (Nat.add_left_cancel h)

end Markers

namespace Spine

def values : Paint rank R 1 := fun _ x => M.spine (x.val+1)

def marked := probe R (values M R 0)

def pair := [complete M R,marked M R]

theorem pair_eq : pair M R = probes M R (values M R) := by
  simp [pair,probes,marked,names,List.ofFn_succ]

theorem linear : Independent (coords R.width).items (pair M R) := by
  rw [pair_eq]
  exact probes_independent M R _

theorem separates (pos : 0 < rank M.b) : Separates M R (values M R) := by
  constructor
  · intro x _
    refine ⟨0,fun eq => ?_⟩
    exact Nat.succ_ne_zero x.val (M.spine_injective pos (j := 0) eq)
  · intro x y _ _ same
    exact Fin.ext (Nat.succ.inj (M.spine_injective pos (same 0)))

theorem reduction (pos : 0 < rank M.b) :
    Plain (R.D rank) (R.C rank) (pair M R) ↔ R.Feasible := by
  rw [pair_eq]
  exact probes_iff (separates M R pos)

end Spine
end JCA.BitPins
