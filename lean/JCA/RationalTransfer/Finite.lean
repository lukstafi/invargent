import JCA.RationalSound
import JCA.RationalReplay.Spec

/- Embed the finite source trees into rational trees over an extended
   signature. The image excludes all fresh symbols, even below the root. -/
namespace JCA.RationalTransfer

variable {S T X : Type} {r : S → Nat} {rank : T → Nat}
    (emb : S → T) (same : ∀ f, rank (emb f) = r f)

def embed : Tree r → Rational.Tree rank
  | .node f args => .node (emb f) fun i => embed (args (Fin.cast (same f) i))

def Finite (t : Rational.Tree rank) := ∃ z : Tree r, t = embed emb same z

theorem injective (inj : ∀ {a b}, emb a = emb b → a = b)
    {x y : Tree r} (eq : embed emb same x = embed emb same y) : x = y := by
  induction x generalizing y with
  | node f args ih =>
    cases y with
    | node g bs =>
      rw [embed,embed] at eq
      have h := inj (Rational.Tree.node.inj eq).1
      subst g
      apply congrArg
      funext i
      have children := eq_of_heq (Rational.Tree.node.inj eq).2
      exact ih i (congrFun children (Fin.cast (same f).symm i))

theorem eval_embed (p : Pattern r X) (θ : X → Tree r) :
    Rational.eval (fun x => embed emb same (θ x)) (Rational.Sound.term emb same p) =
      embed emb same (p.eval θ) := by
  induction p <;> simp_all only [Rational.eval,Rational.Sound.term,Pattern.eval,embed]

theorem holds_iff (inj : ∀ {a b}, emb a = emb b → a = b)
    (D : Constraint r X) (θ : X → Tree r) :
    Rational.Holds (Rational.Sound.map emb same D) (fun x => embed emb same (θ x)) ↔
      Holds D θ := by
  rw [Rational.Sound.map_iff]
  simp only [eval_embed,Holds]
  constructor
  · exact fun h e m => injective emb same inj (h e m)
  · exact fun h e m => congrArg _ (h e m)

variable {emb same}

theorem Finite.root {f : T} {args : Fin (rank f) → Rational.Tree rank}
    (h : Finite emb same (.node f args)) : ∃ a, f = emb a := by
  obtain ⟨t,e⟩ := h
  cases t with | node g bs =>
    rw [embed] at e
    exact ⟨g,(Rational.Tree.node.inj e).1⟩

theorem Finite.child {f : T} {args : Fin (rank f) → Rational.Tree rank}
    (h : Finite emb same (.node f args)) (i : Fin (rank f)) :
    Finite emb same (args i) := by
  obtain ⟨t,e⟩ := h
  cases t with | node g bs =>
    rw [embed] at e
    obtain ⟨rfl,children⟩ := Rational.Tree.node.inj e
    exact ⟨_,congrFun (eq_of_heq children) i⟩

end JCA.RationalTransfer
