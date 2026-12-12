import JCA.Maximal.Local
import JCA.Maximal.Stages

namespace JCA.Maximal.Relax
open Pattern Certificate
open Thesis.Tuples (size nodes sum)

variable {S X T : Type} {rank : S → Nat} {n : Nat}

theorem terms_length (p : Pattern rank X) : (terms p).length = size p := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [terms,List.length_cons,flatten_length,sum_names,size]
    simp only [ih]

theorem smaller {p q : Pattern rank X} (m : p ∈ terms q) : size p ≤ size q := by
  induction q with
  | hole => cases List.mem_singleton.mp m; exact Nat.le_refl _
  | node g args ih =>
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.le_refl _
    obtain ⟨_,mem,h⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    rw [size]
    exact Nat.le_succ_of_le (Nat.le_trans (ih i h) (in_sum (List.mem_ofFn.mpr ⟨i,rfl⟩)))

theorem product_size [BEq T] (t : T) (ps : Fin n → List T) (choices : Fin n → List X)
    (h : ∀ i, (choices i).length = 2 ^ (ps i).count t) :
    (Decision.tuples n choices).length = 2 ^ (List.ofFn ps).flatten.count t := by
  induction n with
  | zero => simp [Decision.tuples]
  | succ n ih =>
    rw [Decision.tuples,List.ofFn_succ,List.flatten_cons,List.count_append,Nat.pow_add,
      ← h 0,← ih (fun i => ps i.succ) (fun i => choices i.succ) (fun i => h i.succ)]
    generalize choices 0 = xs
    induction xs with
    | nil => simp
    | cons x xs step =>
      rw [List.flatMap_cons,List.length_append,List.length_map,step,List.length_cons,
        Nat.succ_mul,Nat.add_comm]

variable [DecidableEq S] [DecidableEq X]
attribute [local instance] Decision.termEq

theorem choices_length (t q : Pattern rank X) :
    (choices t q).length = 2 ^ (terms q).count t := by
  induction q with
  | hole x =>
    simp only [choices,terms,List.count_cons,beq_iff_eq]
    split <;> rfl
  | node g args ih =>
    simp only [choices,List.length_append,List.length_map,product_size t _ _ ih,terms,List.count_cons,
      beq_iff_eq]
    split
    · rename_i eq
      subst t
      have zero : (List.ofFn (fun i => terms (args i))).flatten.count (node g args) = 0 := by
        apply List.count_eq_zero.mpr
        intro h
        obtain ⟨_,mem,h⟩ := List.mem_flatten.mp h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
        have le := smaller h
        rw [size] at le
        exact Nat.not_le_of_lt (Nat.lt_succ_of_le (in_sum (List.mem_ofFn.mpr ⟨i,rfl⟩))) le
      rw [zero]; rfl
    · simp

def subtrees (Q : Tuple rank n X) := (names n).flatMap fun i => terms (Q i)

omit [DecidableEq S] [DecidableEq X] in
theorem subtrees_size (Q : Tuple rank n X) : (subtrees Q).length = nodes (names n) Q := by
  simp only [subtrees,List.length_flatMap,terms_length,nodes,sum]

omit [DecidableEq S] [DecidableEq X] in
theorem subtrees_eq (Q : Tuple rank n X) :
    subtrees Q = (List.ofFn (fun i => terms (Q i))).flatten := by
  rw [subtrees,List.flatMap_def,names,Thesis.Tuples.ofFn_map]

/-- Exact number of local candidates before the strictness and branch
    tests. The empty subset is counted once for each distinct subtree. -/
theorem local_size (Q : Tuple rank n X) :
    (neighbors Q).length =
      sum (Decision.distinct (subtrees Q)) (fun t => 2 ^ (subtrees Q).count t) := by
  rw [neighbors,List.length_flatMap,sum]
  change (List.map _ (Decision.distinct (subtrees Q))).sum = _
  rw [subtrees_eq]
  congr 2
  funext t
  exact product_size _ _ _ (fun i => choices_length t (Q i))

theorem local_bound (Q : Tuple rank n X) (k : Nat)
    (bounded : ∀ t ∈ subtrees Q, (subtrees Q).count t ≤ k) :
    (neighbors Q).length ≤ nodes (names n) Q * 2 ^ k := by
  rw [local_size,← subtrees_size]
  have le := Decision.minimal (Decision.distinct_nodup (subtrees Q))
    (ys := subtrees Q) (fun t h => (Decision.mem_distinct ..).mp h)
  exact Nat.le_trans (sum_bound fun t h => Nat.pow_le_pow_right (by decide)
    (bounded t ((Decision.mem_distinct ..).mp h))) (Nat.mul_le_mul_right _ le)

end JCA.Maximal.Relax
