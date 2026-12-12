import JCA.RationalWire.Wires

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

abbrev Expr (X Y : Type) := Pattern (arity (X := X)) Y

def rhs (m : Monitor X) (t : Test) (first : Bool) : Expr X (Wire X) :=
  match t,first with
  | .forward i _ _,true =>
    .node .cons (four
      (.node (.tag m false i) (fun j => nomatch j))
      (.node (.clock m false i) (fun j => nomatch j))
      (.node (.payload m false i) (fun j => nomatch j))
      (.hole (field m .tail i)))
  | .backward i _ _,true => .hole (field m .tail i)
  | .forward _ j _,false | .backward _ j _,false => .hole (field m .mid j)
  | .cross _ _,true => .hole (.inl m.watch)
  | .cross j _,false => .hole (exit m j)

def firstView (m : Monitor X) (s : Trace X) (x : T X) : Test → T X
  | .forward i _ _ => start m s i
  | .backward i _ _ => s.tail i
  | .cross _ _ => x

def secondView (s : Trace X) : Test → T X
  | .forward _ j _ | .backward _ j _ => s.mid j
  | .cross j _ => s.exit j

theorem first_eq (m : Monitor X) (t : Test) (v : Val X) :
    Rational.eval v (rhs m t true) = firstView m (localTrace v m) (v (.inl m.watch)) t := by
  cases t with
  | backward | cross => rfl
  | forward i j h =>
    rw [rhs,Rational.eval,firstView,start,cons]
    apply congrArg (Rational.Tree.node _)
    funext k
    simp only [four]
    split
    · rw [Rational.eval,tag]
      apply congrArg (Rational.Tree.node _)
      funext a; exact nomatch a
    · split
      · rw [Rational.eval,zero]
        apply congrArg (Rational.Tree.node _)
        funext a; exact nomatch a
      · split
        · rw [Rational.eval,leaf]
          apply congrArg (Rational.Tree.node _)
          funext a; exact nomatch a
        · rfl

theorem second_eq (m : Monitor X) (t : Test) (v : Val X) :
    Rational.eval v (rhs m t false) = secondView (localTrace v m) t := by
  cases t <;> rfl

def Tests (b : Bool) (v : Val X) :=
  ∀ m t, v (test m t) = Rational.eval v (rhs m t (decide (b = m.flip)))

theorem check_of {v w : Val X} (a : Tests false v) (b : Tests true w)
    {G : T X → T X → Prop} (ok : ∀ x, G (v x) (w x)) (m : Monitor X) :
    Check G m (watch (data v) (data w) m) (trace v w m) := by
  have edge (t : Test) := ok (test m t)
  unfold Tests at a b
  simp only [a,b] at edge
  cases e : m.flip <;>
    simp only [e,decide_true,Bool.false_eq_true,Bool.true_eq_false,decide_false,
      first_eq,second_eq] at edge <;>
    (constructor
     · intro i j h
       simpa [orient,trace,e,combine,firstView,secondView,start] using edge (.forward i j h)
     · intro i j h
       simpa [orient,trace,e,combine,firstView,secondView] using edge (.backward i j h)
     · intro j h
       simpa [orient,watch,trace,e,data,combine,firstView,secondView] using edge (.cross j h))

end JCA.RationalWire
