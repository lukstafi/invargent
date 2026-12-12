import JCA.RationalTrees.Network

namespace JCA.RationalTrees
open RationalReplay

variable {X Q : Type} {x y : T X} {tr : Monitor X → Trace X}

def Matched (tr : Monitor X → Trace X) (x y : T X) :=
  (HasAtom x ∧ HasAtom y) ∨
    ∃ m p, (x,y) = localPair m (tr m) p ∨ (y,x) = localPair m (tr m) p

/-- Ignore the direction of a port while checking one branch of a trace.
    The colours inside the observations will recover the direction. -/
def Related (tr : Monitor X → Trace X) (x y : T X) :=
  ∃ (Q : Type) (l r : Q → T X), SoundPorts l r tr ∧
    (Generated l r x y ∨ Generated l r y x)

theorem Related.of_check {l r : Q → T X} {f : Bool} (ports : SoundPorts l r tr)
    (rel : orient f (Generated l r) x y) : Related tr x y := by
  refine ⟨Q,l,r,ports,?_⟩
  cases f
  · exact .inl rel
  · exact .inr rel

theorem Related.symm (h : Related tr x y) : Related tr y x := by
  obtain ⟨Q,l,r,ports,h⟩ := h
  exact ⟨Q,l,r,ports,h.symm⟩

theorem Related.split (h : Related tr x y) : Matched tr x y ∨
    ∃ f xs ys, x = Rational.Tree.node f xs ∧ y = Rational.Tree.node f ys ∧
      ∀ i, Related tr (xs i) (ys i) := by
  obtain ⟨Q,l,r,ports,h⟩ := h
  rcases h with forward | back
  · rcases forward.cases with ⟨q,rfl,rfl⟩ | ⟨f,xs,ys,eq,eq',each⟩
    · left
      rcases ports q with old | ⟨m,p,e⟩
      · exact .inl old
      refine .inr ⟨m,p,?_⟩
      unfold pair swapIf at e
      split at e
      · exact .inr (congrArg Prod.swap e)
      · exact .inl e
    · exact .inr ⟨f,xs,ys,eq,eq',fun i => ⟨Q,l,r,ports,.inl (each i)⟩⟩
  · rcases back.cases with ⟨q,rfl,rfl⟩ | ⟨f,xs,ys,eq,eq',each⟩
    · left
      rcases ports q with old | ⟨m,p,e⟩
      · exact .inl old.symm
      refine .inr ⟨m,p,?_⟩
      unfold pair swapIf at e
      split at e
      · exact .inl (congrArg Prod.swap e)
      · exact .inr e
    · exact .inr ⟨f,ys,xs,eq',eq,fun i => ⟨Q,l,r,ports,.inr (each i)⟩⟩

theorem Related.node {f : Letter X} {xs : Fin (arity f) → T X}
    (h : Related tr (.node f xs) y) :
    Matched tr (.node f xs) y ∨
      ∃ ys, y = Rational.Tree.node f ys ∧ ∀ i, Related tr (xs i) (ys i) := by
  rcases h.split with a | ⟨g,as,bs,eq,eq',each⟩
  · exact .inl a
  obtain ⟨rfl,k⟩ := Rational.Tree.node.inj eq
  cases eq_of_heq k
  exact .inr ⟨_,eq',each⟩

theorem Related.nullary {f : Letter X} {xs : Fin (arity f) → T X}
    (h : Related tr (.node f xs) y) (k : arity f = 0) :
    Matched tr (.node f xs) y ∨ y = Rational.Tree.node f xs := by
  rcases h.node with a | ⟨ys,rfl,_⟩
  · exact .inl a
  right
  congr 1
  funext i
  have := i.isLt
  omega

/-- Each level compares the same left and right vertex classes. -/
def next (b : Bool) (i j : Idx) := if b then near j i else near i j

theorem headEq {a b : T X} (h : a = b) : a.val [] = b.val [] := congrArg (·.val []) h

theorem fork_inj {a b c d : T X} (h : fork a b = fork c d) : a = c ∧ b = d := by
  have k := eq_of_heq (Rational.Tree.node.inj h).2
  exact ⟨congrFun k ⟨0,by simp [arity]⟩,congrFun k ⟨1,by simp [arity]⟩⟩

theorem cons_inj {a b c d e f g h : T X} (eq : cons a b c d = cons e f g h) :
    a = e ∧ b = f ∧ c = g ∧ d = h := by
  have k := eq_of_heq (Rational.Tree.node.inj eq).2
  exact ⟨congrFun k ⟨0,by simp [arity]⟩,congrFun k ⟨1,by simp [arity]⟩,
    congrFun k ⟨2,by simp [arity]⟩,congrFun k ⟨3,by simp [arity]⟩⟩

theorem tick_inj (h : tick x = tick y) : x = y :=
  congrFun (eq_of_heq (Rational.Tree.node.inj h).2) ⟨0,by simp [arity]⟩

theorem fork_eta (a : Fin 2 → T X) :
    Rational.Tree.node .fork a = fork (a 0) (a 1) := by
  unfold fork
  congr 1
  funext i
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl|rfl <;> rfl

theorem cons_eta (a : Fin 4 → T X) :
    Rational.Tree.node .cons a = cons (a 0) (a 1) (a 2) (a 3) := by
  unfold cons
  congr 1
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> rfl

theorem tick_eta (a : Fin 1 → T X) :
    Rational.Tree.node .tick a = tick (a 0) := by
  unfold tick
  congr 1
  funext i
  have h : i = 0 := by omega
  subst i; rfl

end JCA.RationalTrees
