import JCA.Restricted.Spine

namespace JCA.Restricted
open Pattern Programs

/-- A variable occurring in one index of T or Eᵢ cannot occur in another
    index of the same application. Repeats inside one index are allowed. -/
def NoCross {S X : Type} {r : S → Nat} (P : Program r X) :=
  ∀ i, (∀ x y v, occurs v (P.K i x) → occurs v (P.K i y) → x = y) ∧
       (∀ x y v, occurs v (P.U i x) → occurs v (P.U i y) → x = y)

end JCA.Restricted

namespace JCA.Restricted.Separate
open Binary Binary.Problem Binary.Signature Pattern Branching Programs
open Tagged (old key tag key_inj tag_eval old_eq)

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index)

abbrev Public (R : Problem L H) := R.Var ⊕ Bool
abbrev Field (H I : Type) := Coord H I ⊕ Unit

def bits : Cover Bool := ⟨[false,true],by rintro (_|_) <;> simp⟩
def one : Cover Unit := ⟨[()],by simp⟩

def con (i : Bool) : JCA.Eqn arity R.Var :=
  (E.C i).head (by intro h; have e := (E.one_equation i).2; rw [h] at e; cases e)

omit [DecidableEq H] in
theorem singleton (i : Bool) : E.C i = [con E i] := by
  have h := (E.one_equation i).2
  obtain ⟨e,eq⟩ := List.length_eq_one_iff.mp h
  have same : con E i = e := (List.head_eq_iff_head?_eq_some _).mpr (by rw [eq]; rfl)
  rw [same,eq]

def oldK (i : Bool) (v : R.Var) : Pattern Tagged.rank (Field H I) :=
  (old.term (Fixed.K E i v)).sub (fun y => hole (.inl y))

def half (i : Bool) (p : Term R.Var) :=
  tag false (pack (oldK E i) E.variables.items) ((old.term p).sub (oldK E i))

def columns (i : Bool) : Public R → Pattern Tagged.rank (Field H I)
  | .inl v => oldK E i v
  | .inr false => hole (.inr ())
  | .inr true => tag i (half E i (con E i).lhs) (half E i (con E i).rhs)

def consume (i : Bool) : Field H I → Pattern Tagged.rank (Field H I)
  | .inl y => hole (.inl y)
  | .inr _ => tag i (hole (.inr ())) (hole (.inr ()))

/-- The last field of Eᵢ is its only tested field. The other arguments
    pass through. Kᵢ packs the entire premise into T's sole argument. -/
def program : Program Tagged.rank Unit where
  xs := ⟨[()],by simp,by simp⟩
  β _ := Field H I
  γ _ := Field H I
  beta _ := Fixed.enumerate (E.coords.sum one)
  gamma _ := Fixed.enumerate (E.coords.sum one)
  K i _ := pack (columns E i) (E.variables.sum bits).items
  U := consume

theorem separate : NoCross (program E) := by
  intro i
  refine ⟨fun _ _ _ _ _ => rfl,?_⟩
  change ∀ x y v, occurs v (consume i x) → occurs v (consume i y) → x = y
  rintro (x|_) (y|_) (v|_) <;> simp [consume,tag,occurs]
  exact fun a b => a.symm.trans b

theorem unary : (program E).rank .tag = 1 := rfl

end JCA.Restricted.Separate
