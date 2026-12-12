import JCA.PairRun.Layout
import JCA.PairWords.Reduction

namespace JCA.PairRun
open Words (Letter Signature System Solvable)
variable {S A H : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

/-- Restrict a tuple of answer patterns to the used coordinates. -/
theorem restrict (es : System A (Fin m))
    (P : Fin (count (compile s b f es).n) → Pattern rank H) :
    let out := compile s b f es
    let p := PairWords.compile s b f es
    Answers out.D out.C (inst P) ↔ Answers p.d p.c (inst (P ∘ index)) := by
  intro out p
  have hd : out.D = OffsetRun.place index ∘ p.d := by funext i; cases i <;> rfl
  have hc : out.C = OffsetRun.place index ∘ p.c := by funext i; cases i <;> rfl
  rw [hd,hc]
  exact OffsetRun.on_pattern index p.d p.c P

theorem reduction (ne : s.g ≠ b) (inj : ∀ {x y}, f x = f y → x = y) (mono : Monadic.Mono rank)
    (es : System A (Fin m)) : (compile s b f es).Yes ↔ Solvable es :=
  (build_iff s b f _).trans (PairWords.reduction s b f ne inj mono es)

end JCA.PairRun
