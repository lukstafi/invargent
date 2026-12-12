import JCA.RationalCode.Syntax

namespace JCA.RationalCode
open RationalTrees RationalReplay
variable {Q X Y : Type}

def numeral : Nat → Rational.Tree rank
  | 0 => .node .zero Fin.elim0
  | n+1 => .node .digit fun _ => numeral n

theorem eval_digits (v : Y → Rational.Tree rank) (n : Nat) :
    Rational.eval v (digits n) = numeral n := by
  induction n with
  | zero =>
    rw [digits,numeral,Rational.eval]
    exact congrArg (Rational.Tree.node _) (funext fun i => nomatch i)
  | succ n ih => simp only [digits,Rational.eval,ih,numeral]

theorem numeral_inj {m n} (h : numeral m = numeral n) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [numeral,numeral] at h
      cases (Rational.Tree.node.inj h).1
  | succ m ih =>
    cases n with
    | zero =>
      rw [numeral,numeral] at h
      cases (Rational.Tree.node.inj h).1
    | succ n =>
      rw [numeral,numeral] at h
      exact congrArg Nat.succ (ih (congrFun (eq_of_heq (Rational.Tree.node.inj h).2) (0 : Fin 1)))

def Fresh (l : Q → Rational.Tree rank) := ∀ q n, l q ≠ numeral n

theorem fresh {p : Q → Pins.Form X Y} [DecidableEq X] (xs : Binary.Cover X)
    (v : Y → Rational.Tree rank) : Fresh (ports (pin xs ∘ p) v) := by
  intro q n h
  unfold ports at h
  change Rational.Tree.node (head (p q).head) _ = numeral n at h
  cases n <;> rw [numeral] at h <;>
    have e := (Rational.Tree.node.inj h).1 <;>
    cases hf : (p q).head <;> simp [hf,head] at e

theorem flip_generated {l r : Q → Rational.Tree rank} {x y}
    (h : Generated l r x y) : Generated r l y x := by
  obtain ⟨R,m,step⟩ := h
  refine ⟨fun a b => R b a,m,fun a b v => ?_⟩
  rcases step _ _ v with ⟨q,s,t⟩ | ⟨f,as,bs,s,t,m⟩
  · exact Or.inl ⟨q,t,s⟩
  · exact Or.inr ⟨f,bs,as,t,s,m⟩

/-- Since neither digit nor zero can be a slot root, the relation must
    match a finite numeral constructor by constructor. -/
theorem match_numeral {l r : Q → Rational.Tree rank} (free : Fresh l)
    {n y} (h : Generated l r (numeral n) y) : y = numeral n := by
  induction n generalizing y with
  | zero =>
    rcases h.cases with ⟨q,e,_⟩ | ⟨f,xs,ys,e,rfl,_⟩
    · exact False.elim (free q _ e.symm)
    rw [numeral] at e ⊢
    obtain rfl := (Rational.Tree.node.inj e).1
    exact congrArg (Rational.Tree.node _) (funext fun i => nomatch i)
  | succ n ih =>
    rcases h.cases with ⟨q,e,_⟩ | ⟨f,xs,ys,e,rfl,next⟩
    · exact False.elim (free q _ e.symm)
    rw [numeral] at e ⊢
    obtain rfl := (Rational.Tree.node.inj e).1
    obtain rfl := eq_of_heq (Rational.Tree.node.inj e).2
    exact congrArg (Rational.Tree.node _) (funext fun i => ih (next i))

end JCA.RationalCode
