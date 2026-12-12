import JCA.Colouring.Blocks

namespace JCA.Colouring.Two
open Pattern
variable {S X : Type} {rank : S → Nat} (K : Kit rank)

def OneHot (x y z : Tree rank) :=
  (x = K.two ∧ y = K.atom ∧ z = K.atom) ∨
  (x = K.atom ∧ y = K.two ∧ z = K.atom) ∨
  (x = K.atom ∧ y = K.atom ∧ z = K.two)

/-- The first three tokens can only be built as blanks or start a
    whole block. A block at offset 1 contradicts the preceding x.
    Offsets 0, 2 and 3 give the three possible positions of the true bit.
    A fourth blank is impossible since the central token is marked. -/
theorem classify {θ : Tree rank → X → Tree rank} {p : Pattern rank X}
    {x y z q : Tree rank → Tree rank}
    (ok : Uses K θ p)
    (eq : ∀ t, p.eval (θ t) = word K t (x t) (y t) (z t) (q t)) :
    OneHot K (x K.atom) (y K.atom) (z K.atom) := by
  let after := fun t => cell K t (z t) (cell K t (y t) (cell K t (z t) (q t)))
  let pivot := fun t => cell K t K.two (after t)
  let third := fun t => cell K t (y t) (pivot t)
  let second := fun t => cell K t (x t) (third t)
  rcases peel K (a := x) (b := second) ok eq with start | ⟨hx,_,ok1,eq1⟩
  · obtain ⟨a,s1⟩ := cell_inj K start
    obtain ⟨_,s2⟩ := cell_inj K s1
    obtain ⟨b,s3⟩ := cell_inj K s2
    obtain ⟨_,s4⟩ := cell_inj K s3
    exact .inl ⟨a,b,(cell_inj K s4).1⟩
  rcases peel K (a := x) (b := third) ok1 eq1 with at1 | ⟨_,_,ok2,eq2⟩
  · exact (K.atom_ne _ _ (hx.symm.trans (cell_inj K at1).1)).elim
  rcases peel K (a := y) (b := pivot) ok2 eq2 with at2 | ⟨hy,_,ok3,eq3⟩
  · obtain ⟨b,s1⟩ := cell_inj K at2
    obtain ⟨_,s2⟩ := cell_inj K s1
    exact .inr (.inl ⟨hx,b,(cell_inj K s2).1⟩)
  rcases peel K (a := fun _ => K.two) (b := after) ok3 eq3 with at3 | ⟨bad,_⟩
  · exact .inr (.inr ⟨hx,hy,(cell_inj K (cell_inj K at3).2).1⟩)
  · exact (K.fork_ne _ _ bad).elim

theorem decode {v : Fin 3 → Tree rank} (h : OneHot K (v 0) (v 1) (v 2)) :
    exactlyOne (fun i => Three.bit (v i)) := by
  have yes : Three.bit K.two = true := Three.invert K true
  have no : Three.bit K.atom = false := Three.invert K false
  rcases h with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
  · refine ⟨0,fun i => ?_⟩
    rcases Kit.cases3 i with rfl | rfl | rfl <;> simp [h0,h1,h2,yes,no]
  · refine ⟨1,fun i => ?_⟩
    rcases Kit.cases3 i with rfl | rfl | rfl <;> simp [h0,h1,h2,yes,no]
  · refine ⟨2,fun i => ?_⟩
    rcases Kit.cases3 i with rfl | rfl | rfl <;> simp [h0,h1,h2,yes,no]

def offset : Fin 3 → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 3

def pad {A : Type} (cons : A → A → A) (b : A) : Nat → A → A
  | 0, u => u
  | n+1, u => cons b (pad cons b n u)

/-- The same number of blanks precedes the block and follows the
    seven bits demanded by the test. -/
theorem align (t : Tree rank) (j : Fin 3) :
    pad K.fork (blank K t) (offset j) (block K t) =
    word K t (Three.truth K (decide ((0 : Fin 3) = j)))
      (Three.truth K (decide ((1 : Fin 3) = j)))
      (Three.truth K (decide ((2 : Fin 3) = j)))
      (pad K.fork (blank K t) (offset j) K.atom) := by
  rcases Kit.cases3 j with rfl | rfl | rfl <;> rfl

theorem pad_eval (b u : Pattern rank X) (n : Nat) (θ : X → Tree rank) :
    (pad K.pair b n u).eval θ = pad K.fork (b.eval θ) n (u.eval θ) := by
  induction n <;> simp_all [pad]

theorem pad_scope (b u : Pattern rank X) (n : Nat) {i : X}
    (h : occurs i (pad K.pair b n u)) : occurs i b ∨ occurs i u := by
  induction n with
  | zero => exact .inr h
  | succ n ih =>
    rw [pad,K.occurs_pair] at h
    exact h.elim Or.inl ih

end JCA.Colouring.Two
