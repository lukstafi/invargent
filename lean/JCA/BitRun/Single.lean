import JCA.BitRun.SAT
import JCA.BitRun.WordOutput

namespace JCA.BitRun
open Words Monadic

def singleBudget (l : Nat) := total l + Word.budget (limit l)

theorem single_degree (l : Nat) : singleBudget l ≤ singleBudget 1 * (l+1)^10 := by
  rw [singleBudget,singleBudget,Nat.add_mul]
  apply Nat.add_le_add (total_degree l)
  rw [Word.budget,Word.budget,Nat.mul_assoc,show 10 = 5*2 by rfl,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limit_degree l) _)

variable {S I T : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem sat_limit :
    (Direct.sat U mono alphabet is D C).length ≤ limit (Direct.size alphabet is D C) := by
  unfold Direct.sat
  rw [Unary.Links.compile_size]
  exact Nat.le_trans (clauses_le _ _ _) (size_bound U mono alphabet is D C)

/-- A supplied target letter suffices, even when the source has none.
    The same-signature specialization uses an actual unary symbol. -/
def singleRun (a : T) :
    DAG.Run (Word.pack a (Direct.sat U mono alphabet is D C))
      (singleBudget (Direct.size alphabet is D C)) :=
  (run U mono alphabet is D C).bind
    (n := Word.budget (limit (Direct.size alphabet is D C))) (Word.pack a)
    fun cs eq => (Word.compile a cs).weaken
      (Word.budget_mono (by rw [eq]; exact sat_limit U mono alphabet is D C))

def singleExecute (a : T) :=
  let r := singleRun U mono alphabet is D C a
  (r.result,r.ticks)

variable (a : T) (A : Alphabet rank) (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is)
include A all cover

theorem single_reduction :
    let l := Direct.size alphabet is D C
    let out := singleExecute U mono alphabet is D C a
    out.2 ≤ singleBudget 1 * (l+1)^10 ∧
    Direct.cells out.1.2 ≤ Direct.singleBound 1 * (l+1)^5 ∧
    (Solvable out.1.2 ↔ HasPrefixAnswer U D C) := by
  intro l
  simp only [singleExecute]
  refine ⟨Nat.le_trans (singleRun U mono alphabet is D C a).bound (single_degree l),?_⟩
  rw [(singleRun U mono alphabet is D C a).correct]
  refine ⟨?_,(Word.solvable _ _).trans (Direct.prefix_sat U mono alphabet is D C A all cover)⟩
  have bound := Nat.mul_le_mul_left 28 (Direct.sat_size U mono alphabet is D C)
  rw [← Word.output_size a,← Nat.mul_assoc] at bound
  exact bound

theorem single_plain :
    let l := Direct.size alphabet is D C
    let out := singleExecute (fun _ => False) mono alphabet is D C a
    out.2 ≤ singleBudget 1 * (l+1)^10 ∧
    Direct.cells out.1.2 ≤ Direct.singleBound 1 * (l+1)^5 ∧
    (Solvable out.1.2 ↔ HasAnswer D C) := by
  obtain ⟨h,t,eq⟩ := single_reduction (fun _ => False) mono alphabet is D C a A all cover
  exact ⟨h,t,eq.trans (Constants.plain_iff A D C).symm⟩

theorem single_tiny :
    let out := (singleExecute U mono alphabet is D C a).1
    (∃ τ, Satisfies τ out.2 ∧ ∀ i, (τ i).length ≤ 2) ↔ HasPrefixAnswer U D C := by
  simp only [singleExecute]
  rw [(singleRun U mono alphabet is D C a).correct]
  exact (Unary.Links.tiny_iff a _ _ _ (Direct.simple is _)).trans
    (Direct.guarded_iff (U := U) (mono := mono) (D := D) (C := C) (Monadic.listed all) cover A)

end JCA.BitRun
