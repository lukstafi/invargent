import JCA.Direct.Answer
import JCA.Words.Written

namespace JCA.Direct
open Monadic Words
variable {S I H : Type} {rank : S → Nat} {n : Nat}

theorem spell_size (w : List (Letter rank)) (p : Pattern rank H) :
    Colouring.size (spell w p) = w.length + Colouring.size p := by
  induction w with
  | nil => simp [spell]
  | cons a w ih => rw [spell,step_size,ih,List.length_cons]; omega

theorem rebuild_size (p : Flat rank H) :
    Colouring.size (rebuild p) = p.word.length + 1 := by
  rw [rebuild,spell_size]
  cases p.leaf with
  | inr => rfl
  | inl z =>
    simp only [Colouring.size]
    have nil (f : Fin (rank z.val) → Nat) : List.ofFn f = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,z.property])
    rw [nil]
    rfl

variable [DecidableEq S] (U : Fin n → Prop) [DecidablePred U]
    (mono : Mono rank) (alphabet : List S) (is : List I)
    (D C : I → Constraint rank (Fin n))

include mono in
/-- The exponent counts just the unguarded word symbols. It includes
    no term for the switch table, number of parameters or signature. -/
theorem short [Subsingleton (Letter rank)] (A : Alphabet rank)
    (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is) :
    HasPrefixAnswer U D C ↔
      ∃ P : Fin n → Pattern rank (Fin n), Fresh U P ∧ Answers D C (inst P) ∧
        ∀ x, Colouring.size (P x) ≤ 2 ^ (input is D C + 2 * count is D C) := by
  constructor
  · intro yes
    obtain ⟨σ,v,h⟩ := (guarded_iff (U := U) (mono := mono) (listed all) cover A).mpr yes
    obtain ⟨τ,ok,le⟩ := Unary.Links.short_words (simple is _) h
    obtain ⟨legal,ans⟩ := pattern_ok (U := U) (mono := mono) (D := D) (C := C)
      A (listed all) cover ok
    refine ⟨_,legal,ans,fun x => ?_⟩
    rw [tuple,rebuild_size]
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right Nat.zero_lt_two (plain_size U mono is D C).2)
    have bound := le (.shared x)
    by_cases u : U x
    · simp only [chosen,if_pos u,List.length_nil]
      exact Nat.pow_pos Nat.zero_lt_two
    · simp only [chosen,if_neg u,common]
      exact bound
  · rintro ⟨P,h,ok,_⟩
    exact (prefix_patterns U A D C).mpr ⟨_,P,h,ok⟩

end JCA.Direct
