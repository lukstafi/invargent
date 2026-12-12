import JCA.OffsetRun.Work
import JCA.BitRun.Single

namespace JCA.OffsetRun
open Offsets Polynomial
variable {S A : Type} {rank : S → Nat} {m : Nat}

/-- Compose a nonnegative degree-eight growth bound with a linear
    upper bound on the group count. -/
theorem scaled {f : Nat → Nat} (h : ∀ n, f n ≤ f 1 * (n+1)^8) (a k : Nat) :
    f (a*k+1) ≤ f 1 * (a+2)^8 * (k+1)^8 := by
  have le : a*k+1+1 ≤ (a+2)*(k+1) := by rw [Nat.mul_add,Nat.add_mul]; omega
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans (h _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))

variable (s : Words.Signature rank)

def execute (es : Words.System A (Fin m)) := BitRun.record (run s es)

/-- The one-letter reduction counts the variable range, equations and
    symbol occurrences. The only dependence on the supplied target
    alphabet is its additive contribution to Direct.size. -/
theorem compiled [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : Words.System A (Fin m)) (alphabet : List S) :
    let l := Direct.cells es
    let out := execute s es
    out.2 ≤ budget 1 * 8^8 * (l+1)^8 ∧
    out.1.size alphabet ≤ alphabet.length + space 1 * 8^8 * (l+1)^8 ∧
    (out.1.Yes ↔ Words.Solvable es) := by
  intro l
  unfold execute
  refine BitRun.report (run s es)
    (Nat.le_trans (budget_mono (extent_le es)) (scaled budget_degree 6 l))
    (fun p => p.size alphabet ≤ alphabet.length + space 1 * 8^8 * (l+1)^8 ∧
      (p.Yes ↔ Words.Solvable es)) ?_
  exact ⟨Nat.le_trans (compile_size s es alphabet) (Nat.add_le_add_left
    (Nat.le_trans (space_mono (extent_le es)) (scaled space_degree 6 l)) _),reduction s a mono es⟩

end JCA.OffsetRun
