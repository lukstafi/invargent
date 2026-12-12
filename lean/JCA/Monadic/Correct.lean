import JCA.Monadic.Gap

namespace JCA.Monadic
variable {A C H X : Type} [DecidableEq C] [DecidableEq H]

theorem correct (base other : Ground A C) (diff : base ≠ other)
    {k fuel} {d c : Table A C H X} (sd : Scoped k d) (sc : Scoped k c)
    (enough : d.length ≤ fuel) (σ : X → List A) (τ : Nat → List A) :
    Possible σ τ k (emit fuel k d c) ↔ Valid (realize σ τ d) (realize σ τ c) := by
  induction fuel generalizing d c k τ with
  | zero =>
    cases d with
    | nil => exact conclude_iff base other diff sc σ τ
    | cons => simp at enough
  | succ fuel ih =>
    cases d with
    | nil => exact conclude_iff base other diff sc σ τ
    | cons p d =>
      obtain ⟨a,b⟩ := p
      obtain ⟨tail,heads⟩ := scoped_cons sd
      have l : Stable k a := fun _ _ _ h => (heads _ _ _ h).1
      have r : Stable k b := fun _ _ _ h => (heads _ _ _ h).2
      have rem : d.length ≤ fuel := Nat.le_of_succ_le_succ enough
      rw [emit,realize_cons]
      split
      · rename_i eq
        rw [fixed l r,ih tail sc rem,cancel (a := expand σ τ a) (b := expand σ τ b) eq]
      · rename_i ne
        rw [either,split (a := expand σ τ a) (b := expand σ τ b) ne]
        exact or_congr
          (oriented_iff l r tail sc fun x => ih (tail.next x _) (sc.next x _) (by
            simp [bound,rem]))
          (oriented_iff r l tail sc fun x => ih (tail.next x _) (sc.next x _) (by
            simp [bound,rem]))

end JCA.Monadic
