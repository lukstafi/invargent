import InvarGenT.Rational.Numbers
import InvarGenT.Rational.Linear

namespace InvarGenT.Rational

abbrev Integers := Nat → Int

inductive Ref where
  | num (n : Nat)
  | int (n : Nat)
deriving DecidableEq, Repr

def Ref.eval (A : Numbers) (ρ : Nat → A.V) (ι : Integers) : Ref → A.V
  | .num n => ρ n
  | .int n => A.cast (ι n)

def Ref.code : Ref → Nat
  | .num n => 2*n
  | .int n => 2*n+1

inductive Term where
  | var (v : Ref)
  | rat (n d : Int) (pos : 0 < d)
  | plus (s t : Term)
  | times (s t : Term)
deriving Repr

namespace Term

def whole (i : Int) : Term := .rat i 1 (by decide)

def eval (A : Numbers) (ρ : Nat → A.V) (ι : Integers) : Term → A.V
  | .var v => v.eval A ρ ι
  | .rat n d _ => A.divide d (A.cast n)
  | .plus s t => A.add (s.eval A ρ ι) (t.eval A ρ ι)
  | .times s t => A.prod (s.eval A ρ ι) (t.eval A ρ ι)

theorem whole_eval (A : Numbers) (ρ : Nat → A.V) (ι : Integers) (i : Int) :
    (whole i).eval A ρ ι = A.cast i := by
  simpa [whole,eval,A.mul_one] using A.divisible (show (0 : Int) < 1 by decide) (A.cast i)

theorem eval_embed (A : Numbers) (ρ : Nat → A.Q.V) (ι : Integers) (t : Term) :
    t.eval A (A.embed ∘ ρ) ι = A.embed (t.eval A.fractions ρ ι) := by
  induction t with
  | var v => cases v <;> rfl
  | rat n d pos => exact (A.embed_div pos (A.Q.cast n)).symm
  | plus s t ih jh | times s t ih jh => rw [eval,ih,jh]; rfl

end Term

structure Monomial where
  factors : List Ref
  coeff : Int
deriving DecidableEq, Repr

abbrev Sum := List Monomial

namespace Monomial

/-- Structural insertion keeps concrete test cases reducible in the kernel. -/
def place (x : Ref) : List Ref → List Ref
  | [] => [x]
  | y :: ys => if x.code ≤ y.code then x :: y :: ys else y :: place x ys

theorem place_perm (x : Ref) (ys : List Ref) : (place x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact .refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y _)

def order (xs : List Ref) := xs.foldr place []

theorem ordered_perm (xs : List Ref) : (order xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (place_perm x _).trans (.cons _ ih)


def multiply (x y : Monomial) : Monomial :=
  ⟨order (x.factors ++ y.factors),x.coeff*y.coeff⟩

def scale (k : Int) (m : Monomial) : Monomial := ⟨m.factors,k*m.coeff⟩

variable (A : Numbers) (ρ : Nat → A.V) (ι : Integers)

def product : List Ref → A.V
  | [] => A.cast 1
  | v :: vs => A.prod (v.eval A ρ ι) (product vs)

def eval (m : Monomial) : A.V := A.mul m.coeff (product A ρ ι m.factors)

theorem append (l r : List Ref) :
    product A ρ ι (l ++ r) = A.prod (product A ρ ι l) (product A ρ ι r) := by
  induction l with
  | nil => simp [product,A.prod_cast,A.mul_one]
  | cons v l ih => simp [product,ih,A.prod_assoc]

theorem perm {l r : List Ref} (p : l.Perm r) :
    product A ρ ι l = product A ρ ι r := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [product,product,ih]
  | swap v u l =>
    simp only [product]
    rw [← A.prod_assoc,A.prod_comm (u.eval A ρ ι) (v.eval A ρ ι),A.prod_assoc]
  | trans _ _ ih jh => exact ih.trans jh

theorem multiply_eval (x y : Monomial) :
    (x.multiply y).eval A ρ ι = A.prod (x.eval A ρ ι) (y.eval A ρ ι) := by
  simp only [multiply,eval,perm A ρ ι (ordered_perm _),append,A.prod_scaled]

theorem scale_eval (k : Int) (m : Monomial) :
    (m.scale k).eval A ρ ι = A.mul k (m.eval A ρ ι) := by simp [eval,scale,A.mul_mul]

end Monomial

namespace Sum

def eval (A : Numbers) (ρ : Nat → A.V) (ι : Integers) : Sum → A.V
  | [] => A.cast 0
  | m :: ms => A.add (m.eval A ρ ι) (eval A ρ ι ms)

def scale (k : Int) (ms : Sum) : Sum := ms.map (Monomial.scale k)
def multiply (ms ns : Sum) : Sum := ms.flatMap fun m => ns.map m.multiply

variable (A : Numbers) (ρ : Nat → A.V) (ι : Integers)

theorem append (ms ns : Sum) :
    eval A ρ ι (ms ++ ns) = A.add (eval A ρ ι ms) (eval A ρ ι ns) := by
  induction ms with
  | nil => simp [eval,A.zero_left]
  | cons m ms ih => simp [eval,ih,A.assoc]

theorem scale_eval (k : Int) (ms : Sum) :
    eval A ρ ι (scale k ms) = A.mul k (eval A ρ ι ms) := by
  unfold scale
  induction ms with
  | nil => simp [eval,A.mul_cast]
  | cons m ms ih => simp [eval,Monomial.scale_eval,ih,A.mul_add]

theorem multiply_eval (ms ns : Sum) :
    eval A ρ ι (multiply ms ns) = A.prod (eval A ρ ι ms) (eval A ρ ι ns) := by
  have row (m : Monomial) :
      eval A ρ ι (ns.map m.multiply) = A.prod (m.eval A ρ ι) (eval A ρ ι ns) := by
    induction ns with
    | nil => simp [eval,A.prod_zero]
    | cons n ns ih => simp [eval,Monomial.multiply_eval,ih,A.distribute]
  unfold multiply
  induction ms with
  | nil => simp [eval,A.prod_cast,A.mul_zero]
  | cons m ms ih => simp [eval,append,row,ih,A.distributes]

end Sum
end InvarGenT.Rational

namespace InvarGenT.Rational.Sum

def insert (m : Monomial) : Sum → Sum
  | [] => [m]
  | n :: ns =>
    if m.factors = n.factors then ⟨m.factors,m.coeff+n.coeff⟩ :: ns
    else n :: insert m ns

def collect (ms : Sum) := (ms.foldr insert []).filter fun m => m.coeff != 0

variable (A : Numbers) (ρ : Nat → A.V) (ι : Integers)

theorem insert_eval (m : Monomial) (ns : Sum) :
    eval A ρ ι (insert m ns) = A.add (m.eval A ρ ι) (eval A ρ ι ns) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [insert]
    split
    · rename_i eq
      simp [eval,Monomial.eval,eq,A.add_mul,A.assoc]
    · rw [eval,eval,ih,A.left_comm]

theorem collect_eval (ms : Sum) : eval A ρ ι (collect ms) = eval A ρ ι ms := by
  have all : eval A ρ ι (ms.foldr insert []) = eval A ρ ι ms := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [insert_eval,ih,eval]
  unfold collect
  rw [← all]
  generalize ms.foldr insert [] = ns
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    by_cases z : n.coeff = 0
    · simp [z,eval,Monomial.eval,A.mul_zero,A.zero_left,ih]
    · simp [z,eval,ih]

end InvarGenT.Rational.Sum
