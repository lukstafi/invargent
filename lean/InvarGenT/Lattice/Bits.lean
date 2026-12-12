import InvarGenT.Symbolic.Terms
import InvarGenT.Symbolic.Solver

namespace InvarGenT.Lattice
open Symbolic

/-- Bits are numbered from the left as in the SMT-LIB literal. -/
def bits : (k : Nat) → (Nat → Bool) → BitVec k
  | 0, _ => 0
  | n+1, f => BitVec.cons (f 0) (bits n fun i => f (i+1))

@[simp] theorem read_bits {k i : Nat} (h : i < k) (f : Nat → Bool) :
    (bits k f).getMsbD i = f i := by
  induction k generalizing f i with
  | zero => contradiction
  | succ n ih =>
    cases i with
    | zero => simp [bits]
    | succ i => simp [bits,ih (Nat.lt_of_succ_lt_succ h)]

def subset {n : Nat} (x y : BitVec n) := x ||| y = y

theorem subset_iff {n : Nat} {x y : BitVec n} :
    subset x y ↔ ∀ i < n, x.getMsbD i → y.getMsbD i := by
  constructor
  · intro incl i _ yes
    have h := congrArg (fun z : BitVec n => z.getMsbD i) incl
    simpa [yes] using h.symm
  · intro point
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    by_cases h : x.getMsbD i
    · simp [h,point i hi h]
    · simp [Bool.eq_false_iff.mpr h]

theorem subset_antisymm {n : Nat} (x y : BitVec n) (h : subset x y) (g : subset y x) :
    x = y := by rw [← g,BitVec.or_comm]; exact h

structure Order where
  k : Nat
  le : Nat → Nat → Bool
  refl : ∀ i < k, le i i
  trans : ∀ i < k, ∀ j < k, ∀ l < k, le i j → le j l → le i l

namespace Order
variable (p : Order)

def Up (u : BitVec p.k) :=
  ∀ i j : Fin p.k, p.le i j → u.getMsbD i → u.getMsbD j

instance (u : BitVec p.k) : Decidable (p.Up u) := by unfold Up; infer_instance

abbrev World := {u : BitVec p.k // p.Up u}

def empty : p.World := ⟨0,by simp [Up]⟩
def full : p.World := ⟨BitVec.allOnes p.k,by simp [Up]⟩

def constant (w : p.World) (c : Nat) : BitVec (p.k+1) :=
  BitVec.cons (w.val.getMsbD c) (bits p.k fun i => p.le i c)

@[simp] theorem variable_bit (w : p.World) (c : Nat) :
    (p.constant w c).getMsbD 0 = w.val.getMsbD c := by simp [constant]

@[simp] theorem fixed_bit (w : p.World) (c i : Nat) (h : i < p.k) :
    (p.constant w c).getMsbD (i+1) = p.le i c := by simp [constant,h]

theorem faithful (w : p.World) (i j : Nat) (hi : i < p.k) (hj : j < p.k) :
    subset (p.constant w i) (p.constant w j) ↔ p.le i j := by
  rw [subset_iff]
  constructor
  · intro eq
    specialize eq (i+1) (Nat.succ_lt_succ hi)
    simpa [hi,p.refl i hi] using eq
  · intro h r hr
    cases r with
    | zero => simp only [variable_bit]; exact w.property ⟨i,hi⟩ ⟨j,hj⟩ h
    | succ r =>
      have lt := Nat.lt_of_succ_lt_succ hr
      simp only [fixed_bit _ _ _ _ lt]
      exact fun hr => p.trans _ lt _ hi _ hj hr h

inductive Op where
  | join
  | meet
deriving DecidableEq

def model : SortModel where
  V := BitVec (p.k+1)
  base := 0
  World := p.World
  coord := p.constant
  Op := Op
  op
    | .join => fun x y => x ||| y
    | .meet => fun x y => x &&& y
  le := subset
  antisymm := subset_antisymm
  refl x := by simp [subset]

end Order
end InvarGenT.Lattice
