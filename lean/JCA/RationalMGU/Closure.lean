import JCA.RationalMGU.Written

namespace JCA.Rational.Closure
variable {S V : Type} {rank : S → Nat} (E : Constraint rank V) (xs : List V)

abbrev Point := {p // p ∈ written E xs}

/-- Congruence and constructor decomposition on just the written
    subterms. A variable can be equivalent to a term containing it. -/
inductive Same : Point E xs → Point E xs → Prop
  | ax (e : Eqn rank V) (m : e ∈ E) :
      Same ⟨e.lhs,(sides E xs m).1⟩ ⟨e.rhs,(sides E xs m).2⟩
  | refl (p) : Same p p
  | symm {p q} : Same p q → Same q p
  | trans {p q r} : Same p q → Same q r → Same p r
  | decompose {g : S} {a b : Fin (rank g) → Pattern rank V}
      {ha : .node g a ∈ written E xs} {hb : .node g b ∈ written E xs} :
      Same ⟨.node g a,ha⟩ ⟨.node g b,hb⟩ → (i : Fin (rank g)) →
        Same ⟨a i,child E xs ha i⟩ ⟨b i,child E xs hb i⟩
  | congr {g : S} {a b : Fin (rank g) → Pattern rank V}
      {ha : .node g a ∈ written E xs} {hb : .node g b ∈ written E xs} :
      (∀ i, Same ⟨a i,child E xs ha i⟩ ⟨b i,child E xs hb i⟩) →
        Same ⟨.node g a,ha⟩ ⟨.node g b,hb⟩

def relation : Setoid (Point E xs) :=
  ⟨Same E xs,Same.refl,Same.symm,Same.trans⟩

abbrev Class := Quotient (relation E xs)

def key (p : Pattern rank V) (h : p ∈ written E xs) : Class E xs :=
  Quotient.mk _ ⟨p,h⟩

def classes : List (Class E xs) := (written E xs).attach.map (Quotient.mk (relation E xs))

theorem cover (q : Class E xs) : q ∈ classes E xs := by
  induction q using Quotient.ind with
  | _ p => exact List.mem_map.mpr ⟨p,List.mem_attach _ p,rfl⟩

theorem length : (classes E xs).length = (written E xs).length := by simp [classes]

def Compatible :=
  ∀ {f g : S} {a : Fin (rank f) → Pattern rank V} {b : Fin (rank g) → Pattern rank V}
    {ha : .node f a ∈ written E xs} {hb : .node g b ∈ written E xs},
    Same E xs ⟨.node f a,ha⟩ ⟨.node g b,hb⟩ → f = g

variable {E xs}

theorem Same.sound {θ : V → Tree rank} (h : Holds E θ)
    {p q : Point E xs} (eq : Same E xs p q) : eval θ p.val = eval θ q.val := by
  induction eq with
  | ax e m => exact h e m
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | decompose _ i ih =>
    exact congrFun (eq_of_heq (Tree.node.inj ih).2) i
  | congr _ ih => exact congrArg (Tree.node _) (funext ih)

theorem compatible (xs : List V) {θ : V → Tree rank} (h : Holds E θ) :
    Compatible E xs := by
  intro f g a b ha hb eq
  exact (Tree.node.inj (eq.sound h)).1

def value {θ : V → Tree rank} (h : Holds E θ) : Class E xs → Tree rank :=
  Quotient.lift (fun p => eval θ p.val) (fun _ _ eq => Same.sound h eq)

theorem value_key {θ : V → Tree rank} (h : Holds E θ)
    (p : Pattern rank V) (m : p ∈ written E xs) :
    value h (key E xs p m) = eval θ p := rfl

end JCA.Rational.Closure
