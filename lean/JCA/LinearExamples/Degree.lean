import JCA.LinearExamples.Presentation
import JCA.Polynomial

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

open Polynomial

theorem monotone {a b c d i j k l : Nat} (x : a ≤ i) (y : b ≤ j) (z : c ≤ k)
    (w : d ≤ l) : bound a b c d ≤ bound i j k l := by
  have p := Nat.add_le_add x z
  have q := Nat.add_le_add y z
  have t := Nat.mul_le_mul (Nat.add_le_add p (Nat.mul_le_mul q (Nat.succ_le_succ w)))
    (Nat.succ_le_succ p)
  exact rebuildBound_mono p
    (Nat.add_le_add (Nat.mul_le_mul p (Nat.mul_le_mul_left 2 t)) q) w

def growth {f : Nat → Nat} (a : Growth f) :
    Growth (fun x => x + bound x x x (f x)) :=
  let p := plus linear linear
  let t := times (plus p (times p (plus a (constant 1)))) (plus p (constant 1))
  let h := plus (times p (times (constant 2) t)) p
  plus linear (plus (plus h p)
    (times (plus (times h a) p) (plus (plus h p) (constant 1))))

theorem degree_fixed (n w v r : Nat) :
    n + bound n w v r ≤ (1 + bound 1 1 1 r) * (n+w+v+1)^6 :=
  Nat.le_trans (Nat.add_le_add (by omega : n ≤ n+w+v)
    (monotone (by omega : n ≤ n+w+v) (by omega : w ≤ n+w+v)
      (by omega : v ≤ n+w+v) (Nat.le_refl _)))
    ((growth (constant r)).le _)

theorem degree (n w v r : Nat) :
    n + bound n w v r ≤ (1 + bound 1 1 1 1) * (n+w+v+r+1)^9 :=
  Nat.le_trans (Nat.add_le_add (by omega : n ≤ n+w+v+r)
    (monotone (by omega : n ≤ n+w+v+r) (by omega : w ≤ n+w+v+r)
      (by omega : v ≤ n+w+v+r) (by omega : r ≤ n+w+v+r)))
    ((growth linear).le _)

end JCA.LinearExamples
