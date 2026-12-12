import JCA.BitRun.Degree

namespace JCA.BitRun
open Words Monadic

def total (l : Nat) := Front.budget l + budget (limit l)

theorem total_degree (l : Nat) : total l ≤ total 1 * (l+1)^10 := by
  have prep := Nat.le_trans (Front.degree l)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 5 ≤ 10)))
  rw [total,total,Nat.add_mul]
  apply Nat.add_le_add prep
  rw [budget,budget,Nat.mul_assoc,show 10 = 5*2 by rfl,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (limit_degree l) _)

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    [Subsingleton (Letter rank)]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def finish (p : Front.Prepared rank I n) := Unary.Links.compile p.logic p.links p.words

def backend (p : Front.Prepared rank I n) {l : Nat} (h : size p.logic p.links p.words ≤ l) :
    DAG.Run (finish p) (budget l) :=
  (compile p.logic p.links p.words).weaken (budget_mono h)

/-- Execute the metered front end and feed its computed fields to the
    metered backend. Both reference terms and bounds are proof indices. -/
def run : DAG.Run (Direct.sat U mono alphabet is D C) (total (Direct.size alphabet is D C)) :=
  (Front.prepareRun U mono alphabet is D C).bind
    (n := budget (limit (Direct.size alphabet is D C))) finish
    fun p eq => backend p (by rw [eq]; exact size_bound U mono alphabet is D C)

def execute :=
  let r := run U mono alphabet is D C
  (r.result,r.ticks)

theorem within : Unary.CNF.Within (3 * (execute U mono alphabet is D C).1.length)
    (execute U mono alphabet is D C).1 := by
  simp only [execute,(run U mono alphabet is D C).correct,Direct.sat,Unary.Links.compile_size]
  exact Unary.Links.compile_bound _ _ _

variable (A : Alphabet rank) (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is)
include A all cover

/-- At most one unary symbol suffices for a direct, deterministic
    reduction to bounded 3-CNF. This includes the case of no unary symbols. -/
theorem reduction :
    let l := Direct.size alphabet is D C
    let out := execute U mono alphabet is D C
    out.2 ≤ total 1 * (l+1)^10 ∧
    out.1.length ≤ Direct.satBound 1 * (l+1)^5 ∧
    (ThreeSAT.Sat out.1 ↔ HasPrefixAnswer U D C) := by
  intro l
  simp only [execute]
  refine ⟨Nat.le_trans (run U mono alphabet is D C).bound (total_degree l),?_⟩
  rw [(run U mono alphabet is D C).correct]
  exact ⟨Direct.sat_size ..,Direct.prefix_sat U mono alphabet is D C A all cover⟩

theorem plain_reduction :
    let l := Direct.size alphabet is D C
    let out := execute (fun _ => False) mono alphabet is D C
    out.2 ≤ total 1 * (l+1)^10 ∧
    out.1.length ≤ Direct.satBound 1 * (l+1)^5 ∧
    (ThreeSAT.Sat out.1 ↔ HasAnswer D C) := by
  obtain ⟨h,t,eq⟩ := reduction (fun _ => False) mono alphabet is D C A all cover
  exact ⟨h,t,eq.trans (Constants.plain_iff A D C).symm⟩

theorem certificate :
    let out := (execute U mono alphabet is D C).1
    HasPrefixAnswer U D C ↔
      ∃ bs, bs.length = 3 * out.length ∧ Unary.CNF.check out bs :=
  (reduction U mono alphabet is D C A all cover).2.2.symm.trans
    (Unary.CNF.exact (within U mono alphabet is D C))

end JCA.BitRun
