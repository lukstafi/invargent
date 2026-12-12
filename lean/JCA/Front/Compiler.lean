import JCA.Front.Degree
import JCA.GuardRun
import JCA.Direct.Polynomial

namespace JCA.Front
open Words Monadic Direct Polynomial

def intermediate (l : Nat) := formula l + 3 * copies l + l + tokens l

def total (l : Nat) := budget l + GuardRun.budget (intermediate l)

set_option maxRecDepth 4096 in
theorem intermediate_degree (l : Nat) :
    intermediate l + 1 ≤ (intermediate 1 + 1) * (l+1)^5 := by
  let g : Growth (fun k => intermediate k + 1) := by
    simp only [intermediate,formula,overhead,rowSpan,copies,tokens]
    repeat' first | exact linear | exact constant _ | apply plus | apply times
  exact g.le l

theorem total_degree (l : Nat) : total l ≤ total 1 * (l+1)^10 := by
  have front := Nat.le_trans (degree l)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 5 ≤ 10)))
  rw [total,total,Nat.add_mul]
  apply Nat.add_le_add front
  rw [GuardRun.budget,GuardRun.budget,Nat.mul_assoc,
      show 10 = 5*2 by rfl,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (intermediate_degree l) _)

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem width_bound :
    let p := prepare U mono alphabet is D C
    GuardRun.width p.logic p.links p.words ≤ intermediate (Direct.size alphabet is D C) := by
  obtain ⟨a,b,c,d,e⟩ := fits U mono alphabet is D C
  simp only [span] at a
  simp only [GuardRun.width,prepare,intermediate]
  omega

variable [DecidableEq I] (a b : Letter rank)

def finish (p : Prepared rank I n) := GuardRun.pack a b p.logic p.links p.words

/-- Keep the back end polymorphic. Specializing every nested comparison
    to these concrete wire names costs substantial elaboration time. -/
@[nospecialize, noinline] private def generic {A B X : Type}
    [DecidableEq A] [DecidableEq X] [DecidableEq B]
    (a b : A) (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :=
  GuardRun.packedRun a b cs gs es

@[inline] def backend (p : Prepared rank I n) {l : Nat}
    (h : GuardRun.width p.logic p.links p.words ≤ l) :
    DAG.Run (finish a b p) (GuardRun.budget l) :=
  (generic a b p.logic p.links p.words).weaken (GuardRun.budget_mono h)

def run :=
  (prepareRun U mono alphabet is D C).bind
    (n := GuardRun.budget (intermediate (Direct.size alphabet is D C))) (finish a b)
    fun p eq => backend a b p (by rw [eq]; exact width_bound U mono alphabet is D C)

def execute :=
  let t := run U mono alphabet is D C a b
  (t.result,t.ticks)

variable (A : Alphabet rank) (all : ∀ s, s ∈ alphabet) (cover : ∀ i, i ∈ is) (ne : a ≠ b)
include A all cover ne

/-- From a listed monadic family and a prefix to one system over the
    same alphabet. The first bound charges compiler work. The second
    counts unknown slots, equations and tokens in the result. -/
theorem reduction :
    let l := Direct.size alphabet is D C
    let out := execute U mono alphabet is D C a b
    out.2 ≤ total 1 * (l+1)^10 ∧
    cells out.1.2 ≤ manyBound 1 * (l+1)^5 ∧
    (Solvable out.1.2 ↔ HasPrefixAnswer U D C) := by
  intro l
  simp only [execute]
  let r := run U mono alphabet is D C a b
  refine ⟨Nat.le_trans r.bound (total_degree l),?_⟩
  rw [(run U mono alphabet is D C a b).correct]
  exact ⟨many_size ..,prefix_many U mono alphabet is D C A all cover a b ne⟩

theorem plain_reduction :
    let l := Direct.size alphabet is D C
    let out := execute (fun _ => False) mono alphabet is D C a b
    out.2 ≤ total 1 * (l+1)^10 ∧
    cells out.1.2 ≤ manyBound 1 * (l+1)^5 ∧
    (Solvable out.1.2 ↔ HasAnswer D C) := by
  obtain ⟨h,t,eq⟩ := reduction (fun _ => False) mono alphabet is D C a b A all cover ne
  exact ⟨h,t,eq.trans (Constants.plain_iff A D C).symm⟩

end JCA.Front
