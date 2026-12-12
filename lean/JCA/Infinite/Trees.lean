import JCA.RationalMGU.Base

/- All ranked trees, including finite, regular and nonregular trees.
   Equality compares the symbol, if any, at every finite address. -/
namespace JCA.Infinite
open Rational (View layer)
variable {S X H : Type} {rank : S → Nat}

def Valid (rank : S → Nat) (u : View S) :=
  ∃ A : View S → Prop, A u ∧
    ∀ v, A v → ∃ (f : S) (xs : Fin (rank f) → View S),
      v = layer f xs ∧ ∀ i, A (xs i)

abbrev Tree (rank : S → Nat) := {u : View S // Valid rank u}

namespace Tree

theorem ext {x y : Tree rank} (h : ∀ p, x.val p = y.val p) : x = y :=
  Subtype.ext (funext h)

theorem unfolds {u : View S} (h : Valid rank u) :
    ∃ (f : S) (xs : Fin (rank f) → View S), u = layer f xs ∧ ∀ i, Valid rank (xs i) := by
  obtain ⟨A,root,children⟩ := h
  obtain ⟨f,xs,e,each⟩ := children _ root
  exact ⟨f,xs,e,fun i => ⟨A,each i,children⟩⟩

def node (f : S) (xs : Fin (rank f) → Tree rank) : Tree rank :=
  ⟨layer f (fun i => (xs i).val),by
    refine ⟨fun v => v = layer f (fun i => (xs i).val) ∨ Valid rank v,.inl rfl,?_⟩
    rintro u (rfl|h)
    · exact ⟨_,_,rfl,fun i => .inr (xs i).property⟩
    · obtain ⟨g,a,e,c⟩ := unfolds h
      exact ⟨g,a,e,fun i => .inr (c i)⟩⟩

theorem cases (x : Tree rank) :
    ∃ (f : S) (xs : Fin (rank f) → Tree rank), x = node f xs := by
  obtain ⟨f,xs,e,c⟩ := unfolds x.property
  exact ⟨f,fun i => ⟨_,c i⟩,Subtype.ext e⟩

@[simp] theorem root (f : S) (xs : Fin (rank f) → Tree rank) :
    (node f xs).val [] = some f := rfl

@[simp] theorem child (f : S) (xs : Fin (rank f) → Tree rank) (i : Fin (rank f))
    (p : List Nat) : (node f xs).val (i.val :: p) = (xs i).val p :=
  dif_pos i.isLt

theorem node.inj {f g : S} {a : Fin (rank f) → Tree rank} {b : Fin (rank g) → Tree rank}
    (h : node f a = node g b) : f = g ∧ HEq a b := by
  have heads : f = g := Option.some.inj (show some f = some g from
    congrArg (fun t : Tree rank => t.val []) h)
  subst g
  refine ⟨rfl,heq_of_eq ?_⟩
  funext i
  apply ext
  intro p
  rw [← child f a i,← child f b i,h]

def lift (x : Rational.Tree rank) : Tree rank :=
  ⟨x.val,by
    obtain ⟨xs,h,c⟩ := x.property
    exact ⟨(· ∈ xs),h,c⟩⟩

theorem lift_inj {x y : Rational.Tree rank} : lift x = lift y ↔ x = y :=
  ⟨fun h => Subtype.ext (congrArg (fun t : Tree rank => t.val) h),fun h => h ▸ rfl⟩

theorem lift_node (f : S) (xs : Fin (rank f) → Rational.Tree rank) :
    lift (Rational.Tree.node f xs) = node f (fun i => lift (xs i)) := rfl

end Tree

def eval (θ : X → Tree rank) : Pattern rank X → Tree rank
  | .hole x => θ x
  | .node f xs => Tree.node f (fun i => eval θ (xs i))

def Holds (E : Constraint rank X) (θ : X → Tree rank) :=
  ∀ e ∈ E, eval θ e.lhs = eval θ e.rhs

def projects (E : Constraint rank (X ⊕ H)) (v : X → Tree rank) :=
  ∃ b, Holds E (Sum.elim v b)

theorem lift_eval (θ : X → Rational.Tree rank) (t : Pattern rank X) :
    Tree.lift (Rational.eval θ t) = eval (fun x => Tree.lift (θ x)) t := by
  induction t <;> simp_all only [eval,Rational.eval,Tree.lift_node]

theorem lift_holds (E : Constraint rank X) (θ : X → Rational.Tree rank) :
    Holds E (fun x => Tree.lift (θ x)) ↔ Rational.Holds E θ := by
  simp only [Holds,Rational.Holds,← lift_eval,Tree.lift_inj]

end JCA.Infinite
