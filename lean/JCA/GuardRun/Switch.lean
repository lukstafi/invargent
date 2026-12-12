import JCA.GuardRun.Cost
import JCA.DAG.EqualityRun

namespace JCA.GuardRun
open Words Normalize GuardVar DAG
variable {A B X α β : Type}

/-- Charge for the tag and reconstruction of each item on the left.
    The tail on the right is shared. -/
private def append (ys : List α) : (xs : List α) → Run (xs ++ ys) (2*xs.length + 1)
  | [] => Run.unit ys
  | x::xs => ((Run.unit x).both (append ys xs) List.cons).weaken
    (by rw [List.length_cons]; omega)

@[inline] def concat {m n : Nat} {xs ys : Unit → List α} (l : Work xs m) (r : Work ys n) :
    Run (xs () ++ ys ()) (m + n + (2*(xs ()).length + 1)) :=
  let out := append r.result l.result
  ⟨out.result,l.ticks+r.ticks+out.ticks,by rw [out.correct,l.correct,r.correct],
    Nat.add_le_add (Nat.add_le_add l.bound r.bound) (by rw [← l.correct]; exact out.bound)⟩

/-- The two uses below perform a bounded relabeling with at most two
    tags. A third tick covers scanning and rebuilding the list spine. -/
private def relabel (f : α → β) : (xs : List α) → Run (xs.map f) (3*xs.length + 1)
  | [] => Run.unit []
  | x::xs => ((Run.unit (f x)).both (relabel f xs) List.cons).visit.weaken
    (by rw [List.length_cons]; omega)

-- Inlining erases the cost indices. Otherwise `part` computes the
-- length of its lifted word again when packaging the three equations.
@[inline] private def two {m n : Nat} {x y : Unit → α} (u : Work x m) (v : Work y n) :=
  u.both (v.both (Run.unit []) List.cons) List.cons

@[inline] private def three {m n k : Nat} {x y z : Unit → α}
    (u : Work x m) (v : Work y n) (w : Work z k) :=
  u.both (two v w) List.cons

private def name (x : GuardVar A X B) := (Run.unit (Sum.inr (α := A) x)).visit
private def symbol (x : A) := Run.unit (Sum.inl (β := GuardVar A X B) x)

variable (a b : A)

/-- Build and count all three equations. Reused subexpressions are
    charged at each occurrence. The complement takes a Boolean negation
    and a pair constructor in addition to the name tags. -/
def switch (l : B × Bool) : Run (Switch.check (X := X) a b l) 48 :=
  let u := name (bit (A := A) (X := X) l)
  let v := (name (bit (A := A) (X := X) (l.1,!l.2))).visit.visit
  let i := symbol (X := X) (B := B) a
  let j := symbol (X := X) (B := B) b
  let p := (two u v).both (two i j) Prod.mk
  let q := (two v u).both (two i j) Prod.mk
  let r := (two u i).both (two i (name (flip l))) Prod.mk
  (three p q r).weaken (by decide)

def switches : (c : List (B × Bool)) →
    Run (c.flatMap (Switch.check (X := X) a b)) (56*c.length + 1)
  | [] => Run.unit []
  | l::c => (concat (switch a b l) (switches c)).visit.change List.flatMap_cons.symm |>.weaken
    (by
      have len : (Switch.check (X := X) a b l).length = 3 := rfl
      rw [len,List.length_cons]; omega)

private def last (c : List (B × Bool)) :
    Run ([(c.map fun l => .inr (bit l),[.inl a,.inl b,.inr (slack c)])] :
      System A (GuardVar A X B)) (3*c.length + 1 + 16) :=
  let lhs := relabel (fun l => Sum.inr (bit l) : B × Bool → A ⊕ GuardVar A X B) c
  let rhs := three (symbol (X := X) (B := B) a) (symbol b) (name (slack c))
  ((lhs.both rhs Prod.mk).both (Run.unit []) List.cons).weaken (by omega)

def clause (c : List (B × Bool)) : Run (Switch.clause (X := X) a b c) (65*c.length + 19) :=
  (concat (switches a b c) (last a b c)).weaken (by
    have len := (Switch.check_count (X := X) a b c).1
    omega)

def lift (e : Expr A X) : Run (Switch.lift (B := B) e) (3*e.length + 1) :=
  relabel (Sum.map id original) e

/-- The fixed part of the template stores references to the same g.
    Only the lifted expression traverses an input list. -/
def part (g : Guard A X B) (side : Bool) (e : Expr A X) :
    Run (Switch.part g side e) (3*e.length + 1 + 48) :=
  let lhs := lift (B := B) e
  let x := name (rest g side)
  let p := name (bit (A := A) (X := X) g.cond)
  let q := name (flip (A := A) (X := X) g.cond)
  let first := lhs.both (two x (name (common g))) Prod.mk
  let second := (two x p).both (two p x) Prod.mk
  let third := (two x q).both (two q x) Prod.mk
  (three first second third).weaken (by omega)

def row (g : Guard A X B) :
    Run (Switch.row a b g) (168 + 3*(g.lhs.length + g.rhs.length)) :=
  let left := concat (switch a b g.cond) (part g false g.lhs)
  (concat left (part g true g.rhs)).weaken (by
    have len : (Switch.check (X := X) a b g.cond).length = 3 := rfl
    have count : (Switch.part g false g.lhs).length = 3 := rfl
    rw [List.length_append,len,count]
    omega)

end JCA.GuardRun
