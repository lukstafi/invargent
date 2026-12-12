import JCA.RationalReplay.Criterion
import JCA.RationalReplay.Converse

namespace JCA.RationalReplay.Controls

inductive Symbol where
  | a | b | f

def rank : Symbol → Nat
  | .f => 1
  | _ => 0

def left : Unit → Pin rank Unit := fun _ => ⟨.a,Fin.elim0⟩
def right : Unit → Pin rank Unit := fun _ => ⟨.b,Fin.elim0⟩
def unary : Unit → Pin rank Unit := fun _ => ⟨.f,fun _ => .hole ()⟩
def x : Pattern rank (Unit ⊕ Unit) := .hole (.inr ())
def loop : Constraint rank (Unit ⊕ Unit) := [⟨x,.node .f (fun _ => x)⟩]

theorem all : ∀ u : Unit, u ∈ [()] := by simp

/-- Reading a slot can itself introduce a cycle. The left row pins its
    slot to f(x). The answer x = slot closes that cycle. -/
theorem feedback_yes :
    let C : Constraint rank (Unit ⊕ Unit) := [⟨x,.hole (.inl ())⟩]
    Answer [()] unary right C C := by
  obtain ⟨v,hv⟩ := guarded_exists [()] all unary
  obtain ⟨w,hw⟩ := guarded_exists [()] all right
  apply converse [()] [()] all all (v := v) (w := w)
  · simpa [Row,Rational.Holds,x,Rational.eval,ports] using hv ()
  · simpa [Row,Rational.Holds,x,Rational.eval,ports] using hw ()
  · intro u
    rw [hv u,hw u]
    exact GeneratedF.slot u

/-- With both slots constant, a cyclic graph can still enforce x = f(x). -/
theorem loop_yes : Answer [()] left right loop loop := by
  obtain ⟨v,h⟩ := guarded_exists [()] all unary
  apply converse_generated [()] [()] all all (v := v) (w := v)
  · simpa [loop,Row,Rational.Holds,x,Rational.eval,unary,Pin.val] using h ()
  · simpa [loop,Row,Rational.Holds,x,Rational.eval,unary,Pin.val] using h ()
  · exact fun _ => Generated.diagonal _

theorem no_finite_loop {u v : Unit → Rational.Tree rank} {a b : Rational.Tree rank}
    (h : GeneratedF (ports left u) (ports right v) a b) :
    a ≠ Rational.Tree.node .f (fun _ => a) := by
  induction h with
  | slot q =>
    intro e
    have : Symbol.a = .f := (Rational.Tree.node.inj e).1
    contradiction
  | node g xs ys _ ih =>
    intro e
    obtain rfl := (Rational.Tree.node.inj e).1
    let i : Fin (rank .f) := ⟨0,Nat.zero_lt_succ 0⟩
    have h : xs i = Rational.Tree.node .f xs :=
      congrFun (eq_of_heq (Rational.Tree.node.inj e).2) i
    apply ih i
    exact h.trans (e.trans (congrArg (fun t => Rational.Tree.node .f (fun _ => t)) h.symm))

theorem loop_needs_cycle {v w : Unit → Rational.Tree rank}
    (h : Row left loop v) :
    ¬ ∀ u, GeneratedF (ports left v) (ports right w) (v u) (w u) := by
  intro gen
  apply no_finite_loop (gen ())
  simpa [loop,Row,Rational.Holds,x,Rational.eval] using h

/-- Both rows are individually satisfiable, but the observed pair (b,a)
    reverses the slot (a,b) and has different heads. -/
theorem reverse_no : ¬ Answer [()] left right
    [⟨x,.node .b Fin.elim0⟩] [⟨x,.node .a Fin.elim0⟩] := by
  intro yes
  obtain ⟨v,w,h,k,gen⟩ := forward .a rfl [()] [()] all all
    (fun _ => by simp [left,right]) (fun _ _ _ _ _ _ => rfl) yes
  simp [Row,Rational.Holds,x,Rational.eval] at h k
  have g := gen ()
  rw [h,k] at g
  rcases g.cases with ⟨q,e,_⟩ | ⟨_,_,_,e,d,_⟩
  · have : Symbol.b = .a := (Rational.Tree.node.inj e).1
    contradiction
  · have : Symbol.b = .a := (Rational.Tree.node.inj e).1.trans (Rational.Tree.node.inj d).1.symm
    contradiction

end JCA.RationalReplay.Controls
