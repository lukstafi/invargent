import JCA.GroupRun.Measured
import JCA.Front.Compiler

namespace JCA.GroupRun.Eliminate
open Words (Signature Letter Solvable)

def workFactor := Front.total 1 + budget 1 * (Direct.manyBound 1 + 1)^3
def spaceFactor := 1 + space 1 * (Direct.manyBound 1 + 1)^5

private theorem combine {l m d k q t : Nat} (width : m ≤ q*(l+1)^5)
    (second : t ≤ k*(m+1)^d) : t ≤ k*(q+1)^d * (l+1)^(5*d) := by
  have p : 1 ≤ (l+1)^5 := Nat.pow_pos (Nat.succ_pos _)
  have h : m+1 ≤ (q+1)*(l+1)^5 := by rw [Nat.succ_mul]; omega
  rw [Nat.pow_mul,Nat.mul_assoc k,← Nat.mul_pow]
  exact Nat.le_trans second (Nat.mul_le_mul_left k (Nat.pow_le_pow_left h _))

private theorem combined_work {l m k q t u a : Nat}
    (first : t ≤ k*(l+1)^10) (width : m ≤ q*(l+1)^5) (second : u ≤ a*(m+1)^3) :
    t+u ≤ (k + a*(q+1)^3)*(l+1)^15 := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_trans first (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))) (combine width second)

private theorem combined_size {l m q a letters v : Nat}
    (small : letters ≤ l) (width : m ≤ q*(l+1)^5) (last : v ≤ letters + a*(m+1)^5) :
    v ≤ (1 + a*(q+1)^5)*(l+1)^25 := by
  have h : l+1 ≤ (l+1)^25 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 1 ≤ 25)
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.le_trans last
    (Nat.add_le_add (by omega) (combine width (Nat.le_refl (a*(m+1)^5))))

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    (s : Signature rank) (b : Letter rank) (U : Fin n → Prop) [DecidablePred U]
    (mono : Monadic.Mono rank) (alphabet : List S) (is : List I)
    (D C : I → Constraint rank (Fin n))

/-- Feed the computed word system to the three-row compiler. The
    meter reading is the sum of the two actual runs. -/
def execute : Packet rank × Nat :=
  let q := Front.execute U mono alphabet is D C s.g b
  let r := GroupRun.run s b q.1.2
  (r.result,q.2 + r.ticks)

theorem execute_eq :
    (execute s b U mono alphabet is D C).1 =
      compile s b (Direct.many U mono alphabet is D C s.g b) := by
  simp only [execute,Front.execute]
  rw [(Front.run U mono alphabet is D C s.g b).correct]
  exact (GroupRun.run s b (Direct.many U mono alphabet is D C s.g b)).correct

private theorem front :
    let l := Direct.size alphabet is D C
    let q := Front.execute U mono alphabet is D C s.g b
    q.2 ≤ Front.total 1 * (l+1)^10 ∧
      Direct.cells q.1.2 ≤ Direct.manyBound 1 * (l+1)^5 := by
  intro l
  simp only [Front.execute]
  let r := Front.run U mono alphabet is D C s.g b
  refine ⟨Nat.le_trans r.bound (Front.total_degree l),?_⟩
  rw [(Front.run U mono alphabet is D C s.g b).correct]
  exact Direct.many_size U mono alphabet is D C s.g b

theorem resources :
    let l := Direct.size alphabet is D C
    let out := execute s b U mono alphabet is D C
    out.2 ≤ workFactor*(l+1)^15 ∧ out.1.size alphabet ≤ spaceFactor*(l+1)^25 := by
  let q := Front.execute U mono alphabet is D C s.g b
  obtain ⟨first,width⟩ := front s b U mono alphabet is D C
  obtain ⟨second,sz⟩ := bounds s b alphabet q.1.2
  exact ⟨combined_work first width (Nat.le_trans second (work_degree _)),
    combined_size (by unfold Direct.size; omega) width
      (Nat.le_trans sz (Nat.add_le_add_left (space_degree _) _))⟩

def run : DAG.Run (compile s b (Direct.many U mono alphabet is D C s.g b))
    (workFactor*(Direct.size alphabet is D C + 1)^15) :=
  let out := execute s b U mono alphabet is D C
  ⟨out.1,out.2,execute_eq ..,(resources s b U mono alphabet is D C).1⟩

variable (diff : s.g ≠ b) (all : ∀ x, x ∈ alphabet) (cover : ∀ i, i ∈ is)
include diff all cover

/-- Any listed family with a prefix reduces to three plain
    implications over the same signature. -/
theorem prefix_reduction :
    let l := Direct.size alphabet is D C
    let out := execute s b U mono alphabet is D C
    (out.1.Yes ↔ HasPrefixAnswer U D C) ∧
      out.2 ≤ workFactor*(l+1)^15 ∧ out.1.size alphabet ≤ spaceFactor*(l+1)^25 := by
  refine ⟨?_,resources ..⟩
  rw [execute_eq]
  exact (reduction s b mono diff _).trans (Direct.prefix_many U mono alphabet is D C
    ⟨s.base,s.a,s.g.val,s.diff⟩ all cover s.g b diff)

theorem plain_reduction :
    let l := Direct.size alphabet is D C
    let out := execute s b (fun _ => False) mono alphabet is D C
    (out.1.Yes ↔ HasAnswer D C) ∧
      out.2 ≤ workFactor*(l+1)^15 ∧ out.1.size alphabet ≤ spaceFactor*(l+1)^25 := by
  refine ⟨?_,resources ..⟩
  rw [execute_eq]
  exact (reduction s b mono diff _).trans (Direct.plain_many mono alphabet is D C
    ⟨s.base,s.a,s.g.val,s.diff⟩ all cover s.g b diff)

end JCA.GroupRun.Eliminate
