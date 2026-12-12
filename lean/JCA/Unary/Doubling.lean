import JCA.Unary.Certificate

namespace JCA.Unary.Doubling

/-- x₀ = g and xᵢ₊₁ = xᵢ xᵢ. The written input grows linearly. -/
def chain : Nat → System Unit Nat
  | 0 => [([.inr 0],[.inl ()])]
  | n+1 => ([.inr (n+1)],[.inr n,.inr n]) :: chain n

theorem size (n : Nat) : Bits.size (chain n) = 3*n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bits.size (chain n) + 3 = _
    omega

theorem balanced (n : Nat) : Balanced (chain n) (fun i => 2^i) := by
  induction n with
  | zero => simp [Balanced,chain,length]
  | succ n ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    simp [length,Nat.pow_succ,Nat.mul_two]

theorem sat (n : Nat) : Sat (chain n) :=
  (sat_lengths_iff () _).mpr ⟨_,balanced n⟩

theorem forced {n : Nat} {l} (h : Balanced (chain n) l) :
    ∀ i, i ≤ n → l i = 2^i := by
  induction n with
  | zero =>
    intro i le
    have head := h _ (.head _)
    obtain rfl : i = 0 := by omega
    simpa [length] using head
  | succ n ih =>
    intro i le
    obtain ⟨e,tail⟩ := List.forall_mem_cons.mp h
    obtain eq | left := Nat.eq_or_lt_of_le le
    · subst i
      simpa [length,ih tail n (Nat.le_refl _),Nat.pow_succ,Nat.mul_two] using e
    · exact ih tail i (Nat.le_of_lt_succ left)

theorem exponential {n σ} (ok : Solves (chain n) σ) : (σ n).length = 2^n :=
  forced (Unary.balanced ok) n (Nat.le_refl _)

/-- Count bits in independent little-endian binary numerals, allowing
    the width of each numeral to depend on its value. -/
def count (digits : Nat → List Bool) : Nat → Nat
  | 0 => (digits 0).length
  | n+1 => count digits n + (digits (n+1)).length

theorem needed {n} {digits : Nat → List Bool}
    (ok : Balanced (chain n) (fun x => Bits.value (digits x))) :
    (n+1)*(n+2) ≤ 2 * count digits n := by
  induction n with
  | zero =>
    have big := Bits.value_bound (digits 0)
    rw [show Bits.value (digits 0) = 1 from forced ok 0 (by omega)] at big
    by_cases h : (digits 0).length = 0
    · rw [h] at big; contradiction
    · unfold count; omega
  | succ n ih =>
    have prev := ih (List.forall_mem_cons.mp ok).2
    have pow : Bits.value (digits (n+1)) = 2^(n+1) := forced ok _ (Nat.le_refl _)
    have bits : n+1 < (digits (n+1)).length := by
      have big := Bits.value_bound (digits (n+1))
      rw [pow] at big
      exact Nat.lt_of_not_le (fun le =>
        Nat.not_lt_of_ge (Nat.pow_le_pow_right Nat.zero_lt_two le) big)
    have update : (n+1+1)*(n+1+2) = (n+1)*(n+2) + 2*(n+2) := by
      rw [show n+1+2 = n+2+1 by rfl,Nat.mul_succ,Nat.succ_mul]
      omega
    rw [update,count]
    omega

theorem boundary (n : Nat) :
    Bits.size (chain n) = 3*n + 2 ∧ Sat (chain n) ∧
    ∀ digits, Balanced (chain n) (fun x => Bits.value (digits x)) →
      (n+1)*(n+2) ≤ 2 * count digits n :=
  ⟨size n,sat n,fun _ => needed⟩

end JCA.Unary.Doubling
