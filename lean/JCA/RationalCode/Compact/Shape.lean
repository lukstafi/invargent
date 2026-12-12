import JCA.RationalCode.Compact.Syntax

namespace JCA.RationalCode.Compact
open BinaryCode
variable {S : Type} {r : S → Nat}

theorem zero_ne_pair {b x y} : tree.zero ≠ tree.pair b x y := by
  intro h
  cases (Rational.Tree.node.inj h).1

theorem pair_inj {b b' x y x' y'} (h : tree.pair b x y = tree.pair b' x' y') :
    b = b' ∧ x = x' ∧ y = y' := by
  obtain rfl := Letter.bin.inj (Rational.Tree.node.inj h).1
  have e := eq_of_heq (Rational.Tree.node.inj h).2
  exact ⟨rfl,congrFun e (0 : Fin 2),congrFun e (1 : Fin 2)⟩

theorem pair_parts (b : Bool) (a : Fin (arity (.bin b)) → T) :
    Rational.Tree.node (.bin b) a = tree.pair b (a (0 : Fin 2)) (a (1 : Fin 2)) := by
  apply congrArg (Rational.Tree.node (rank := arity) (.bin b))
  funext i
  have e : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by
    have hi : i.val < 2 := i.isLt
    simp only [Fin.ext_iff]
    change i.val = 0 ∨ i.val = 1
    omega
  rcases e with rfl | rfl <;> rfl

theorem stack_inj {n : Nat} {a b : Fin n → T}
    (h : tree.stack n a = tree.stack n b) : a = b := by
  induction n with
  | zero => exact funext fun i => nomatch i
  | succ n ih =>
    rw [Ops.stack,Ops.stack] at h
    obtain ⟨_,e,d⟩ := pair_inj h
    funext i
    exact Fin.cases d (fun j => congrFun (ih e) j) i

theorem num_inj {m n} (h : tree.num m = tree.num n) : m = n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    rw [Ops.num,Ops.num.eq_1 tree n] at h
    split at h <;> split at h
    · omega
    · exact False.elim (zero_ne_pair h)
    · exact False.elim (zero_ne_pair h.symm)
    · obtain ⟨bit,_,e⟩ := pair_inj h
      have eq := ih (m / 2) (by omega) e
      simp only [decide_eq_decide] at bit
      omega

theorem key_inj {m n} (h : tree.key m = tree.key n) : m = n :=
  num_inj (pair_inj h).2.2

theorem left_below (b : Bool) (x y : T) : Desc x (tree.pair b x y) :=
  Desc.child (rank := arity) (.bin b) (choose x y) (0 : Fin 2)

theorem right_below (b : Bool) (x y : T) : Desc y (tree.pair b x y) :=
  Desc.child (rank := arity) (.bin b) (choose x y) (1 : Fin 2)

theorem arg_below (n : Nat) (a : Fin n → T) (i : Fin n) :
    Desc (a i) (tree.stack n a) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    rw [Ops.stack]
    exact Fin.cases (right_below _ _ _)
      (fun j => (ih (a ∘ Fin.succ) j).trans (left_below _ _ _)) i

namespace Code
variable (c : Code r)

def value (d : Branch r T) := c.node tree d.1 d.2

theorem value_inj {p q : Branch r T} (e : c.value p = c.value q) : p = q := by
  obtain ⟨f,a⟩ := p
  obtain ⟨g,b⟩ := q
  have same : f = g := c.inj (key_inj (pair_inj e).2.1)
  subst g
  exact congrArg (Sigma.mk f) (stack_inj (pair_inj e).2.2)

theorem value_below (p : Branch r T) (i : Fin (r p.1)) :
    Desc (p.2 i) (c.value p) :=
  (arg_below _ _ i).trans (right_below _ _ _)

end Code
end JCA.RationalCode.Compact
