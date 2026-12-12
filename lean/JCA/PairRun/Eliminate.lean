import JCA.PairRun.Listed
import JCA.Front.Compiler

namespace JCA.PairRun.Eliminate
open Words (Signature Letter)

def workFactor := Front.total 1 + (budget 1 + 3) * (Direct.manyBound 1 + 1)^3
def spaceFactor := space 1 * (Direct.manyBound 1 + 1)^5

private theorem enlarge {l a m q : Nat} (first : m ≤ q*(l+1)^5) (small : a ≤ l) :
    m+a+1 ≤ (q+1)*(l+1)^5 := by
  have h : l+1 ≤ (l+1)^5 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 1 ≤ 5)
  rw [Nat.add_mul]
  omega

private theorem compose {l m r k d : Nat} (h : m+1 ≤ r*(l+1)^5) :
    k*(m+1)^d ≤ k*r^d*(l+1)^(5*d) := by
  rw [Nat.pow_mul,Nat.mul_assoc k,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

variable {S T I : Type} {rank : S → Nat} {ar : T → Nat} {n : Nat}
    [DecidableEq S] [DecidableEq I] (s : Signature rank) (b : Letter rank)
    (t : Signature ar) (c : Letter ar) (U : Fin n → Prop) [DecidablePred U]
    (mono : Monadic.Mono rank) (alphabet : List S) (is : List I)
    (D C : I → Constraint rank (Fin n))

/-- The target need not share any symbols with the source. Every
    occurrence of a unary source letter pays for a search in the list. -/
def execute : Packet ar × Nat :=
  let q := Front.execute U mono alphabet is D C s.g b
  let p := Listed.run alphabet Subtype.val t c q.1.2
  (p.result,q.2+p.ticks)

theorem execute_eq :
    (execute s b t c U mono alphabet is D C).1 =
      compile t c (alphabet.idxOf ∘ Subtype.val) (Direct.many U mono alphabet is D C s.g b) := by
  simp only [execute,Front.execute]
  rw [(Front.run U mono alphabet is D C s.g b).correct]
  exact (Listed.run alphabet Subtype.val t c (Direct.many U mono alphabet is D C s.g b)).correct

theorem resources (letters : List T) :
    let l := Direct.size alphabet is D C
    let out := execute s b t c U mono alphabet is D C
    out.2 ≤ workFactor*(l+1)^15 ∧
      out.1.size letters ≤ letters.length + spaceFactor*(l+1)^25 := by
  let l := Direct.size alphabet is D C
  let q := Front.execute U mono alphabet is D C s.g b
  have first : q.2 ≤ Front.total 1 * (l+1)^10 :=
    Nat.le_trans (Front.run U mono alphabet is D C s.g b).bound (Front.total_degree _)
  have cells : Direct.cells q.1.2 ≤ Direct.manyBound 1 * (l+1)^5 := by
    simp only [q,Front.execute]
    rw [(Front.run U mono alphabet is D C s.g b).correct]
    exact Direct.many_size ..
  have wider := enlarge cells (show alphabet.length ≤ l by unfold l Direct.size; omega)
  have second := Listed.work alphabet Subtype.val t c q.1.2
  constructor
  · rw [workFactor,Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans first (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))) (Nat.le_trans second (compose wider))
  · change (Listed.run alphabet Subtype.val t c q.1.2).result.size letters ≤ _
    rw [(Listed.run alphabet Subtype.val t c q.1.2).correct]
    have sz := compile_size t c (alphabet.idxOf ∘ Subtype.val) alphabet.length
      (fun x => Listed.code_le alphabet x.val) letters q.1.2
    exact Nat.le_trans sz
      (Nat.add_le_add_left (Nat.le_trans (space_degree _) (compose wider)) _)

def run : DAG.Run
    (compile t c (alphabet.idxOf ∘ Subtype.val) (Direct.many U mono alphabet is D C s.g b))
    (workFactor*(Direct.size alphabet is D C+1)^15) :=
  let out := execute s b t c U mono alphabet is D C
  ⟨out.1,out.2,execute_eq ..,(resources s b t c U mono alphabet is D C []).1⟩

variable (ne : s.g ≠ b) (diff : t.g ≠ c) (target : Monadic.Mono ar)
    (all : ∀ x, x ∈ alphabet) (cover : ∀ i, i ∈ is)
include ne diff target all cover

theorem prefix_reduction (letters : List T) :
    let l := Direct.size alphabet is D C
    let out := execute s b t c U mono alphabet is D C
    (out.1.Yes ↔ HasPrefixAnswer U D C) ∧
      out.2 ≤ workFactor*(l+1)^15 ∧
      out.1.size letters ≤ letters.length + spaceFactor*(l+1)^25 := by
  refine ⟨?_,resources ..⟩
  exact (Listed.reduction alphabet Subtype.val t c (fun eq => Subtype.ext eq) all diff target
    (Front.execute U mono alphabet is D C s.g b).1.2).trans
    (Front.reduction U mono alphabet is D C s.g b
      ⟨s.base,s.a,s.g.val,s.diff⟩ all cover ne).2.2

theorem plain_reduction (letters : List T) :
    let l := Direct.size alphabet is D C
    let out := execute s b t c (fun _ => False) mono alphabet is D C
    (out.1.Yes ↔ HasAnswer D C) ∧
      out.2 ≤ workFactor*(l+1)^15 ∧
      out.1.size letters ≤ letters.length + spaceFactor*(l+1)^25 := by
  refine ⟨?_,resources ..⟩
  exact (Listed.reduction alphabet Subtype.val t c (fun eq => Subtype.ext eq) all diff target
    (Front.execute (fun _ => False) mono alphabet is D C s.g b).1.2).trans
    (Front.plain_reduction mono alphabet is D C s.g b
      ⟨s.base,s.a,s.g.val,s.diff⟩ all cover ne).2.2

end JCA.PairRun.Eliminate
