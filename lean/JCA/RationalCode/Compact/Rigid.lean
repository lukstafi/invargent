import JCA.RationalCode.Compact.Decode

namespace JCA.RationalCode.Compact
open RationalReplay
variable {Q S X : Type} {r : S → Nat} {l u : Q → T}

/-- Every encoded slot carries a key at its first child. -/
def Keyed (l : Q → T) := ∀ q, ∃ b n t, l q = tree.pair b (tree.key n) t

theorem keyed (c : Code r) (p : Q → Pin r X) (v : X → T) :
    Keyed (ports (c.pin ∘ p) v) := by
  intro q
  change (∃ b n t, (c.pin (p q)).val v = tree.pair b (tree.key n) t)
  rw [Code.eval_pin]
  exact ⟨_,_,_,rfl⟩

/-- A common constructor step, excluding a direct match with a slot. -/
def Same (l u : Q → T) (x y : T) := ∃ f xs ys,
  x = Rational.Tree.node f xs ∧ y = Rational.Tree.node f ys ∧
    ∀ i, Generated l u (xs i) (ys i)

theorem split_pair {b : Bool} {x y z : T} (h : Same l u (tree.pair b x y) z) :
    ∃ v w, z = tree.pair b v w ∧ Generated l u x v ∧ Generated l u y w := by
  obtain ⟨f,xs,ys,e,rfl,next⟩ := h
  obtain rfl := (Rational.Tree.node.inj e).1
  obtain rfl := eq_of_heq (Rational.Tree.node.inj e).2
  exact ⟨_,_,pair_parts b ys,next (0 : Fin 2),next (1 : Fin 2)⟩

theorem common {x y : T} (h : Generated l u x y) (miss : ∀ q, x ≠ l q) :
    Same l u x y := by
  rcases h.cases with ⟨q,e,_⟩ | same
  · exact False.elim (miss q e)
  · exact same

theorem fixed_zero (kl : Keyed l) {y : T} (h : Generated l u tree.zero y) :
    y = tree.zero := by
  have safe (q) : tree.zero ≠ l q := by
    obtain ⟨b,n,t,eq⟩ := kl q
    rw [eq]
    exact zero_ne_pair
  obtain ⟨f,xs,ys,e,rfl,_⟩ := common h safe
  obtain rfl := (Rational.Tree.node.inj e).1
  exact congrArg (Rational.Tree.node _) (funext fun i => nomatch i)

theorem stack_ne_key {n m : Nat} {a : Fin n → T} :
    tree.stack n a ≠ tree.key m := by
  cases n with
  | zero => exact zero_ne_pair
  | succ n =>
    intro e
    cases (pair_inj e).1

/-- A stack and its prefixes cannot be slots. Generation therefore
    preserves its exact length and relates each argument separately. -/
theorem fixed_stack (kl : Keyed l) {n : Nat} {a : Fin n → T} {y : T}
    (h : Generated l u (tree.stack n a) y) :
    ∃ b, y = tree.stack n b ∧ ∀ i, Generated l u (a i) (b i) := by
  induction n generalizing y with
  | zero => exact ⟨a,fixed_zero kl h,fun i => nomatch i⟩
  | succ n ih =>
    have safe (q) : tree.stack (n+1) a ≠ l q := by
      obtain ⟨b,m,t,eq⟩ := kl q
      rw [eq]
      exact fun e => stack_ne_key (pair_inj e).2.1
    rw [Ops.stack] at h safe
    obtain ⟨z,t,rfl,hz,ht⟩ := split_pair (common h safe)
    obtain ⟨b,rfl,next⟩ := ih hz
    refine ⟨Fin.cases t b,?_,?_⟩
    · simp [Ops.stack,Function.comp_def]
    · intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ j => exact next j

theorem fixed_num (kl : Keyed l) {n : Nat} {y : T}
    (h : Generated l u (tree.num n) y) : y = tree.num n := by
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    rw [Ops.num] at h ⊢
    split at h
    · rename_i e
      rw [if_pos e]
      exact fixed_zero kl h
    · rename_i pos
      have safe (q) :
          tree.pair (decide (n % 2 = 1)) tree.zero (tree.num (n / 2)) ≠ l q := by
        obtain ⟨b,m,t,eq⟩ := kl q
        rw [eq]
        exact fun e => zero_ne_pair (pair_inj e).2.1
      obtain ⟨z,t,rfl,hz,ht⟩ := split_pair (common h safe)
      rw [if_neg pos,fixed_zero kl hz,ih (n / 2) (by omega) ht]

theorem fixed_key (kl : Keyed l) {n : Nat} {y : T}
    (h : Generated l u (tree.key n) y) : y = tree.key n := by
  have safe (q) : tree.key n ≠ l q := by
    obtain ⟨b,m,t,eq⟩ := kl q
    rw [eq]
    exact fun e => zero_ne_pair (pair_inj e).2.1
  obtain ⟨z,t,rfl,hz,ht⟩ := split_pair (common h safe)
  rw [fixed_zero kl hz,fixed_num kl ht]
  rfl

end JCA.RationalCode.Compact
