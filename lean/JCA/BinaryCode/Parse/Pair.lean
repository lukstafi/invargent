import JCA.BinaryCode.Parse.Label

namespace JCA.BinaryCode
open RationalReplay Parse

variable {Q : Type} {l r : Q → B} {t x y : B}

namespace Parse

def Reads (t : B) (p : B × B) :=
  ∃ u v, t = bin.fork (bin.fork (bin.fork u p.1) v) p.2 ∧ Even u ∧ Even v

theorem Reads.unique {p q : B × B} (a : Reads t p) (b : Reads t q) : p = q := by
  obtain ⟨_,_,e,_⟩ := a
  obtain ⟨_,_,f,_⟩ := b
  have h := fork_inj (e.symm.trans f)
  exact Prod.ext (fork_inj (fork_inj h.1).1).2 h.2

theorem Reads.odd {p : B × B} (a : Reads t p) : ¬ Even t := by
  obtain ⟨_,_,rfl,ev,_⟩ := a
  exact Parse.odd (.step _ _ ev)

theorem pair_odd (u v : B) : ¬ Even (bin.pair u v) :=
  odd (.step _ _ .atom)

/-- The outer and inner forks have odd left-spine lengths. The middle
    fork has even left-spine length, but its right child is even and a
    wrapper's right child is odd. All three forks have to match. -/
theorem Reads.pass {a b : B} (ok : Safe l r) (h : Generated l r x y)
    (p : Reads x (a,b)) :
    ∃ c d, Reads y (c,d) ∧ Generated l r a c ∧ Generated l r b d := by
  obtain ⟨u,v,rfl,eu,ev⟩ := p
  obtain ⟨s,d,rfl,hs,hd⟩ := Parse.pass ok h (no_layer (.step _ _ eu))
  have clean (k : Nat) (w : B) : bin.fork (bin.fork u a) v ≠ bin.layer k w := by
    intro eq
    rw [(fork_inj eq).2] at ev
    exact pair_odd _ _ ev
  obtain ⟨z,v',rfl,hz,hv⟩ := Parse.pass ok hs clean
  obtain ⟨u',c,rfl,hu,hc⟩ := Parse.pass ok hz (no_layer eu)
  exact ⟨c,d,⟨u',v',rfl,even_sync ok hu eu,even_sync ok hv ev⟩,hc,hd⟩

end Parse

open Classical in
/-- Read two subtrees from a guarded pair. -/
noncomputable def split (t : B) : Option (B × B) :=
  if h : ∃ p, Reads t p then some h.choose else none

theorem split_iff {p : B × B} : split t = some p ↔ Reads t p := by
  unfold split
  split
  · rename_i h
    exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun r => congrArg some (h.choose_spec.unique r)⟩
  · rename_i h
    exact ⟨fun e => (nomatch e), fun a => (h ⟨p,a⟩).elim⟩

@[simp] theorem split_pair (x y : B) : split (bin.pair x y) = some (x,y) :=
  split_iff.mpr ⟨bin.atom,bin.atom,rfl,.atom,.atom⟩

theorem split_even (h : Even t) : split t = none := by
  cases e : split t with
  | none => rfl
  | some p => exact ((split_iff.mp e).odd h).elim

@[simp] theorem split_layer (k : Nat) (t : B) : split (bin.layer k t) = none :=
  split_even (.step _ _ .atom)

@[simp] theorem split_atom : split bin.atom = none := split_even .atom

theorem split_desc (h : split t = some (x,y)) : Desc x t ∧ Desc y t := by
  obtain ⟨u,v,rfl,_⟩ := split_iff.mp h
  exact ⟨(fork_desc u x).2.trans
    ((fork_desc _ v).1.trans (fork_desc _ y).1), (fork_desc _ _).2⟩

theorem split_sync (ok : Safe l r) (h : Generated l r x y) :
    (split x = none ∧ split y = none) ∨
      ∃ a b c d, split x = some (a,b) ∧ split y = some (c,d) ∧
        Generated l r a c ∧ Generated l r b d := by
  cases ex : split x with
  | none =>
    left
    refine ⟨rfl,?_⟩
    cases ey : split y with
    | none => rfl
    | some p =>
      obtain ⟨c,d⟩ := p
      obtain ⟨a,b,g,_⟩ := Reads.pass ok.swap (reverse h) (split_iff.mp ey)
      have e := split_iff.mpr g
      rw [ex] at e
      contradiction
  | some p =>
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d,g,hc,hd⟩ := Reads.pass ok h (split_iff.mp ex)
    exact .inr ⟨a,b,c,d,rfl,split_iff.mpr g,hc,hd⟩

end JCA.BinaryCode
