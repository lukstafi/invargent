import JCA.Monadic.Names
import JCA.Words.Auxiliary

namespace JCA.Tandem
open Words Pattern
variable {S H : Type} {rank : S → Nat} {n : Nat}

/-- One row, with data Z declared before the alternating inputs p
    and outputs Y. Its premise is the matching Yᵢ = Zᵢ, its conclusion
    sets every input to the same constant. -/
structure Test (s : Signature rank) (p : Fin n → H)
    (Z Y : Fin n → Pattern rank H) : Prop where
  inj : ∀ i j, p i = p j → i = j
  early : ∀ i j, ¬ occurs (p i) (Z j)
  order : ∀ i j, occurs (p i) (Y j) → i ≤ j
  sat : ∃ θ, ∀ i, (Y i).eval θ = (Z i).eval θ
  pin : ∀ θ, (∀ i, (Y i).eval θ = (Z i).eval θ) → ∀ i, θ (p i) = s.base

namespace Test
variable {s : Signature rank} {p : Fin n → H}
    {Z Y : Fin n → Pattern rank H} (t : Test s p Z Y)
include t

theorem seen (i) : ∃ j, occurs (p i) (Y j) := by
  classical
  obtain ⟨θ,h⟩ := t.sat
  apply Classical.byContradiction
  intro miss
  let ρ := fun x => if x = p i then s.tip else θ x
  have fixed (u : Pattern rank H) (no : ¬ occurs (p i) u) : u.eval ρ = u.eval θ :=
    congr_eval u fun x uses => if_neg (show x ≠ p i from fun e => no (e ▸ uses))
  have bad := t.pin ρ (fun j => by
    rw [fixed (Y j) (fun hit => miss ⟨j,hit⟩),fixed _ (t.early i j),h]) i
  exact s.distinct (by simpa [ρ] using bad.symm)

variable (mono : Monadic.Mono rank)
include mono

/-- A parameter at i can occur only at or after i. The last output
    must therefore take the last parameter. Work backwards. -/
theorem diagonal (i) : occurs (p i) (Y i) := by
  suffices ∀ k (j : Fin n), n ≤ j.val + k → occurs (p j) (Y j) from
    this n i (by omega)
  intro k
  induction k with
  | zero => intro j h; omega
  | succ k ih =>
    intro j h
    obtain ⟨u,hit⟩ := t.seen j
    have le := t.order j u hit
    by_cases e : j = u
    · rwa [← e] at hit
    have later := ih u (by omega)
    have eq := ((Monadic.in_flat mono _ _).mp hit).symm.trans
      ((Monadic.in_flat mono _ _).mp later)
    exact (e (t.inj _ _ (Sum.inr.inj eq))).elim

theorem words : ∃ w : Fin n → List (Letter rank), ∀ i, Y i = spell (w i) (.hole (p i)) :=
  Classical.skolem.mp fun i => chain mono (t.diagonal mono i)

end Test
end JCA.Tandem
