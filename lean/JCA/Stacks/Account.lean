import JCA.Stacks.Timed

namespace JCA.Stacks

/-- Every state on a nonempty path satisfies the same register bound.
    On an empty path use the separate bound for its endpoint. -/
def Safe {S : Type} (N : List (Counter.Edge S)) (limit : Nat) (x y : Counter.Config S) :=
  Counter.Step N x y ∧ Fits limit x ∧ Fits limit y

variable {Q A : Type} {c : Codec A} {M : List (Edge Q A)}

theorem Walk.account {n k x y} (p : Walk c M n k x y) {m l initial}
    (before : Ledger c M initial m l x) :
    Ledger c M initial (m+n) (l+k) y ∧
    Path (Safe (compile c M) (c.base^(initial.height+(m+n)))) k x y := by
  induction p generalizing m l with
  | refl => exact ⟨before,.refl _⟩
  | @cons n k x y z step _ ih =>
    have next := ledger_step c M initial step before
    obtain ⟨after,rest⟩ := ih next
    rw [← Nat.add_assoc m,show l+(k+1) = l+1+k by omega]
    refine ⟨after,.cons ⟨step,?_,?_⟩ rest⟩
    · exact before.fits.mono (Nat.pow_le_pow_right c.positive (by omega))
    · exact next.fits.mono (Nat.pow_le_pow_right c.positive (by omega))

theorem Walk.read {n k x y} (p : Walk c M n k (encode c M x) (encode c M y)) :
    Weighted c M n k x y ∧
    Path (Safe (compile c M) (c.base^(x.height+n))) k (encode c M x) (encode c M y) := by
  have h := p.account ((ledger_encode c M x 0 0 x).mpr (.refl _))
  rw [Nat.zero_add,Nat.zero_add,ledger_encode] at h
  exact h

theorem exact_counts (c : Codec A) (M : List (Edge Q A)) (n k : Nat) (x y : Config Q A) :
    Walk c M n k (encode c M x) (encode c M y) ↔ Weighted c M n k x y :=
  ⟨fun p => p.read.1,Weighted.walk⟩

theorem exact_length (c : Codec A) (M : List (Edge Q A)) (k : Nat) (x y : Config Q A) :
    Path (Counter.Step (compile c M)) k (encode c M x) (encode c M y) ↔
      ∃ n, Weighted c M n k x y := by
  constructor
  · intro p
    obtain ⟨n,w⟩ := walk_of_path c M p
    exact ⟨n,w.read.1⟩
  · rintro ⟨n,w⟩
    exact w.walk.path

end JCA.Stacks
