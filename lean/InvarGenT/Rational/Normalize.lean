import InvarGenT.Rational.Polynomial

namespace InvarGenT.Rational

/-- A positive denominator shared by the whole sum. -/
structure Polynomial where
  numerator : Sum
  den : Int
  pos : 0 < den
deriving Repr

namespace Polynomial

def plus (p q : Polynomial) : Polynomial :=
  ⟨Sum.scale q.den p.numerator ++ Sum.scale p.den q.numerator,
    p.den * q.den,Int.mul_pos p.pos q.pos⟩

def times (p q : Polynomial) : Polynomial :=
  ⟨Sum.multiply p.numerator q.numerator,p.den * q.den,Int.mul_pos p.pos q.pos⟩

def subtract (p q : Polynomial) : Sum :=
  Sum.collect (Sum.scale q.den p.numerator ++ Sum.scale (-p.den) q.numerator)

end Polynomial

namespace Term

def normalize : Term → Polynomial
  | .var v => ⟨[⟨[v],1⟩],1,by decide⟩
  | .rat n d pos => ⟨[⟨[],n⟩],d,pos⟩
  | .plus s t => s.normalize.plus t.normalize
  | .times s t => s.normalize.times t.normalize

variable (A : Numbers) (ρ : Nat → A.V) (ι : Integers)

theorem normalize_eval (t : Term) :
    Sum.eval A ρ ι t.normalize.numerator = A.mul t.normalize.den (t.eval A ρ ι) := by
  induction t with
  | var v => simp [eval,normalize,Sum.eval,Monomial.eval,Monomial.product,A.prod_one,
      A.mul_one,A.zero]
  | rat n d pos => simp [eval,normalize,Sum.eval,Monomial.eval,Monomial.product,A.mul_cast,
      A.divisible pos,A.zero]
  | plus s t ih jh =>
    simp only [normalize,Polynomial.plus,Sum.append,Sum.scale_eval,ih,jh,eval]
    rw [A.mul_swap,A.mul_mul,A.mul_mul,A.mul_add]
  | times s t ih jh =>
    simp only [normalize,Polynomial.times,Sum.multiply_eval,ih,jh,eval,A.prod_scaled]

/-- Clearing the two denominators uses one common positive multiplier.
    A product such as (m/2)(n/3) is compared with k at scale six. -/
theorem subtract_test (s t : Term) :
    A.le (Sum.eval A ρ ι (s.normalize.subtract t.normalize)) (A.cast 0) ↔
      A.le (s.eval A ρ ι) (t.eval A ρ ι) := by
  have pos := Int.mul_pos s.normalize.pos t.normalize.pos
  rw [Polynomial.subtract,Sum.collect_eval,Sum.append,Sum.scale_eval,Sum.scale_eval,
    normalize_eval,normalize_eval,← A.neg_mul,A.mul_swap t.normalize.den s.normalize.den,
    A.mul_mul,A.mul_mul,A.shift,A.neg_neg,A.zero_left,A.scale pos]

end Term
end InvarGenT.Rational

namespace InvarGenT.Rational

/-- The integer part may be nonlinear in integer arguments. -/
structure Affine where
  body : Linear
  bias : Integers → Int

def Affine.plus (a b : Affine) : Affine :=
  ⟨.plus a.body b.body,fun ι => a.bias ι + b.bias ι⟩

def Affine.eval (A : Numbers) (ρ : Nat → A.V) (ι : Integers) (a : Affine) :=
  A.add (a.body.eval A.toAxis ρ) (A.cast (a.bias ι))

def intProduct : List Ref → Option (Integers → Int)
  | [] => some (fun _ => 1)
  | .num _ :: _ => none
  | .int i :: vs => (fun f ι => ι i * f ι) <$> intProduct vs

def Monomial.linear (m : Monomial) : Option Affine :=
  match m.factors with
  | [.num i] => some ⟨.scale m.coeff (.var i),fun _ => 0⟩
  | vs => (fun f => ⟨.zero,fun ι => m.coeff * f ι⟩) <$> intProduct vs

def Sum.linear : Sum → Option Affine
  | [] => some ⟨.zero,fun _ => 0⟩
  | m :: ms => do
    let a ← m.linear
    let b ← linear ms
    pure (a.plus b)

variable (A : Numbers) (ρ : Nat → A.V) (ι : Integers)

theorem intProduct_eval {vs : List Ref} {f : Integers → Int} (h : intProduct vs = some f) :
    Monomial.product A ρ ι vs = A.cast (f ι) := by
  induction vs generalizing f with
  | nil => cases h; rfl
  | cons v vs ih =>
    cases v with
    | num => contradiction
    | int i =>
      rw [intProduct] at h
      obtain ⟨g,eq,rfl⟩ := Option.map_eq_some.mp h
      rw [Monomial.product,Ref.eval,ih eq,A.prod_cast,A.mul_cast]

theorem Monomial.linear_eval {m : Monomial} {a : Affine} (h : m.linear = some a) :
    a.eval A ρ ι = m.eval A ρ ι := by
  unfold linear at h
  split at h
  · rename_i i eq
    cases h
    simp [Affine.eval,Linear.eval,eval,eq,product,Ref.eval,A.prod_one,A.zero]
  · obtain ⟨f,eq,rfl⟩ := Option.map_eq_some.mp h
    simp [Affine.eval,Linear.eval,eval,intProduct_eval A ρ ι eq,A.mul_cast,A.zero_left]

theorem Sum.linear_eval {ms : Sum} {a : Affine} (h : linear ms = some a) :
    a.eval A ρ ι = eval A ρ ι ms := by
  induction ms generalizing a with
  | nil =>
    cases h
    exact A.zero _
  | cons m ms ih =>
    cases hb : m.linear <;> cases hc : linear ms <;> simp [linear,hb,hc] at h
    subst a
    rw [eval,← Monomial.linear_eval A ρ ι hb,← ih hc]
    simp only [Affine.eval,Affine.plus,Linear.eval]
    rw [A.exchange _ (A.cast _) _ (A.cast _),A.cast_add]

end InvarGenT.Rational
