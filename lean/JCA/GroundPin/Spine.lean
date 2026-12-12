import JCA.LinearExamples.Solve
import JCA.Partition.Triples

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

/-- A constant and a symbol with a distinguished argument. -/
structure Alphabet (rank : S → Nat) where
  a : S
  zero : rank a = 0
  g : S
  first : Fin (rank g)

namespace Alphabet
variable (A : Alphabet rank)

def base : Tree rank := .node A.a (fun i => False.elim (by have := i.isLt; have := A.zero; omega))

theorem diff : A.g ≠ A.a := by
  intro eq
  have := A.first.isLt
  have h : rank A.g = 0 := (congrArg rank eq).trans A.zero
  omega

def signature : JCA.Alphabet rank := ⟨A.base,A.g,A.a,A.diff⟩

def wrap (t : Tree rank) : Tree rank :=
  .node A.g (fun i => if i = A.first then t else A.base)

def tower : Nat → Tree rank → Tree rank
  | 0, t => t
  | k+1, t => A.wrap (tower k t)

def spine (k : Nat) := A.tower k A.base

theorem tower_spine (k l : Nat) : A.tower k (A.spine l) = A.spine (k+l) := by
  induction k with
  | zero => rw [tower,Nat.zero_add]
  | succ k ih => rw [tower,ih,Nat.succ_add]; rfl

theorem tower_inj (k : Nat) {v w : Tree rank} (h : A.tower k v = A.tower k w) : v = w := by
  induction k with
  | zero => exact h
  | succ k ih =>
    apply ih
    have eq := congrFun (eq_of_heq (Tree.node.inj h).2) A.first
    simpa only [if_pos rfl] using eq

def build : Nat → Pattern rank H → Pattern rank H
  | 0, p => p
  | k+1, p => node A.g (fun i => if i = A.first then build k p else lift A.base)

theorem eval_build (k : Nat) (p : Pattern rank H) (ρ : H → Tree rank) :
    (A.build k p).eval ρ = A.tower k (p.eval ρ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [build,eval,tower,wrap]
    congr 1
    funext i
    split <;> simp [ih]

/-- Follow the first argument while the root remains g.
    Other children need not be constants at the low witness. -/
noncomputable def length : Tree rank → Nat := by
  classical
  exact fun t => t.rec fun s _ ih =>
    if eq : s = A.g then ih (eq.symm ▸ A.first) + 1 else 0

theorem length_base : A.length A.base = 0 := by
  simp [length,base,Ne.symm A.diff]

theorem length_node (xs : Fin (rank A.g) → Tree rank) :
    A.length (.node A.g xs) = A.length (xs A.first) + 1 := by
  simp [length]

theorem length_spine (k : Nat) : A.length (A.spine k) = k := by
  induction k with
  | zero => exact A.length_base
  | succ k ih =>
    change A.length (.node A.g (fun i => if i = A.first then A.spine k else A.base)) = k+1
    rw [length_node,if_pos rfl,ih]

theorem positive {k : Nat} (h : 0 < k) : A.spine k ≠ A.base := by
  intro eq
  have e := congrArg A.length eq
  rw [length_spine,length_base] at e
  omega

end Alphabet

end JCA.GroundPin
