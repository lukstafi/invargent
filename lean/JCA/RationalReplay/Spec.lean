import JCA.RationalReplay.Pair
import JCA.RationalMGU.Base

namespace JCA.RationalReplay
variable {S Q X H : Type} {rank : S → Nat}

/-- A slot is fixed by a finite term with a constructor at the root.
    The subterms may read any of the ordinary coordinates. -/
structure Pin (rank : S → Nat) (X : Type) where
  head : S
  args : Fin (rank head) → Pattern rank X

def Pin.term (p : Pin rank X) : Pattern rank X := .node p.head p.args

def Pin.val (p : Pin rank X) (v : X → Rational.Tree rank) :=
  Rational.Tree.node p.head (fun i => Rational.eval v (p.args i))

def ports (p : Q → Pin rank X) (v : X → Rational.Tree rank) :=
  fun q => (p q).val v

def premise (qs : List Q) (p : Q → Pin rank X) : Constraint rank (Q ⊕ X) :=
  JCA.equations qs fun q => (p q).term.sub (Pattern.hole ∘ Sum.inr)

def Row (p : Q → Pin rank X) (C : Constraint rank (Q ⊕ X)) (v : X → Rational.Tree rank) :=
  Rational.Holds C (Sum.elim (ports p v) v)

def Satisfies (D C : Constraint rank X) (R : (X → Rational.Tree rank) → Prop) :=
  (∃ v, R v ∧ Rational.Holds D v) ∧
    (∀ v, R v → Rational.Holds D v → Rational.Holds C v)

/-- One finite system of equations, projected along its extra
    variables, must activate and validate both implications. -/
def Answer (qs : List Q) (l r : Q → Pin rank X) (C D : Constraint rank (Q ⊕ X)) :=
  ∃ (H : Type) (E : Constraint rank ((Q ⊕ X) ⊕ H)),
    Satisfies (premise qs l) C (Rational.projects E) ∧
    Satisfies (premise qs r) D (Rational.projects E)

theorem holds_premise {qs : List Q} (allQ : ∀ q, q ∈ qs)
    (p : Q → Pin rank X) (a : Q → Rational.Tree rank) (v : X → Rational.Tree rank) :
    Rational.Holds (premise qs p) (Sum.elim a v) ↔ a = ports p v := by
  rw [premise,Rational.holds_equations allQ,funext_iff]
  simp only [Rational.eval_sub,Function.comp_apply,Rational.eval,Sum.elim_inr,ports,Pin.val,Pin.term]

theorem decompose (v : Q ⊕ X → Rational.Tree rank) :
    v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by funext i; cases i <;> rfl

theorem pinned {qs : List Q} (allQ : ∀ q, q ∈ qs) {p : Q → Pin rank X}
    {v : Q ⊕ X → Rational.Tree rank} (h : Rational.Holds (premise qs p) v) :
    v ∘ Sum.inl = ports p (v ∘ Sum.inr) := by
  rw [decompose v] at h
  exact (holds_premise allQ p _ _).mp h

theorem GeneratedF.pattern {l r : Q → Rational.Tree rank} {a b : Rational.Tree rank}
    (h : GeneratedF l r a b) : ∃ t, a = Rational.eval l t ∧ b = Rational.eval r t := by
  induction h with
  | slot q => exact ⟨.hole q,rfl,rfl⟩
  | node f xs ys _ ih =>
    obtain ⟨ts,e⟩ := Classical.skolem.mp ih
    exact ⟨.node f ts,congrArg (Rational.Tree.node f) (funext fun i => (e i).1),
      congrArg (Rational.Tree.node f) (funext fun i => (e i).2)⟩

end JCA.RationalReplay
