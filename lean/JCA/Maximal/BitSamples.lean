import JCA.Maximal.Difference

namespace JCA.Maximal.Samples.Bits
open Pattern Certificate

variable {S X Y : Type} {rank : S → Nat} {n k : Nat}

theorem same_bits {x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : ∀ i : Fin k, x.testBit i.val = y.testBit i.val) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lt : i < k
  · exact h ⟨i,lt⟩
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt lt)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

theorem both {x : Nat} (lo : 0 < x) (hi : x + 1 < 2 ^ k) (b : Bool) :
    ∃ i : Fin k, x.testBit i.val = b := by
  apply Classical.byContradiction
  intro miss
  cases b with
  | false =>
    have h : x = 2 ^ k - 1 := by
      apply same_bits (k := k) (by omega) (by omega)
      intro i
      rw [Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
      cases he : x.testBit i.val with
      | true => rfl
      | false => exact (miss ⟨i,he⟩).elim
    omega
  | true =>
    have h : x = 0 := by
      apply same_bits (k := k) (by omega) (by omega)
      intro i
      rw [Nat.zero_testBit]
      exact Bool.eq_false_iff.mpr (fun e => miss ⟨i,e⟩)
    omega

def marker (A : Alphabet rank) (b : Bool) : Tree rank :=
  .node (if b then A.second else A.first) (fun _ => A.base)

theorem inject (A : Alphabet rank) {x y} (h : marker A x = marker A y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact (A.diff (Tree.node.inj h).1).elim
  · exact (A.diff (Tree.node.inj h).1.symm).elim
  · rfl

variable [DecidableEq X] (Q : Tuple rank n X)

def support := Decision.distinct (Thesis.Tuples.holes (names n) Q)

theorem mem (x : X) : x ∈ support Q ↔ Visible Q x := by
  simp [support,Thesis.Tuples.holes,List.mem_flatMap,Visible,mem_names]

/-- With r distinct visible residuals use the least k with r+2 ≤ 2^k.
    Codes 0 and 2^k-1 are reserved for the constant columns. -/
def length := ((support Q).length + 1).log2 + 1

theorem length_iff (k) : length Q ≤ k ↔ (support Q).length + 2 ≤ 2 ^ k :=
  Nat.log2_lt (Nat.succ_ne_zero _)

def code (x : X) := (support Q).idxOf x + 1

theorem limit {x} (h : Visible Q x) : code Q x + 1 < 2 ^ length Q := by
  have lt := List.idxOf_lt_length ((mem Q x).mpr h)
  have bound := (length_iff Q _).mp (Nat.le_refl _)
  unfold code
  omega

variable (A : Alphabet rank)
def tests (i : Fin (length Q)) (x : X) := marker A ((code Q x).testBit i.val)

theorem separates : Separates Q (tests Q A) := by
  constructor
  · intro x h g
    by_cases eq : A.first = g
    · obtain ⟨i,hi⟩ := both (x := code Q x) (Nat.succ_pos _) (limit Q h) true
      refine ⟨i,?_⟩
      rw [tests,hi]
      exact fun _ bad => A.diff (eq.trans (Tree.node.inj bad).1.symm)
    · obtain ⟨i,hi⟩ := both (x := code Q x) (Nat.succ_pos _) (limit Q h) false
      refine ⟨i,?_⟩
      rw [tests,hi]
      exact fun _ bad => eq (Tree.node.inj bad).1
  · intro x y hx hy eq
    have same : code Q x = code Q y := same_bits
      (Nat.lt_trans (Nat.lt_succ_self _) (limit Q hx))
      (Nat.lt_trans (Nat.lt_succ_self _) (limit Q hy)) (fun i => inject A (eq i))
    have ix := idx ((mem Q x).mpr hx)
    have iy := idx ((mem Q y).mpr hy)
    rw [Nat.succ.inj same] at ix
    exact Option.some.inj (ix.symm.trans iy)

theorem exact : Exact Q (tests Q A) :=
  haveI : Nonempty (Fin (length Q)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  sufficient A (separates Q A)

variable [DecidableEq S] [DecidableEq Y] (P : Tuple rank n Y)

def counterexample := difference A.base P Q (tests Q A) (names (length Q))

theorem counterexample_iff :
    counterexample Q A P = none ↔ Above (inst P) (inst Q) :=
  haveI : Nonempty (Fin (length Q)) := ⟨⟨0,Nat.succ_pos _⟩⟩
  difference_none A.base P A (separates Q A) mem_names

end JCA.Maximal.Samples.Bits
