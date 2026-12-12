import JCA.LowerRun.Bridge
import JCA.Front.Compiler

namespace JCA.LowerRun.Eliminate
open Words

/-- Compose the front-end work bound with the linear cost of rendering
    the numbered word system. -/
def total := Front.total 1 + 1503*Direct.manyBound 1 + 571

def space (coefficient : Nat) := 69 + 168*coefficient

private theorem work_bound {l t u cells k q : Nat}
    (first : t ≤ k*(l+1)^10) (size : cells ≤ q*(l+1)^5)
    (second : u ≤ 1503*cells+571) :
    t + u ≤ (k + 1503*q + 571)*(l+1)^10 := by
  have grow : (l+1)^5 ≤ (l+1)^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have gt : 1 ≤ (l+1)^10 := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 1503]
  have := Nat.le_trans size (Nat.mul_le_mul_left q grow)
  omega

private theorem size_bound {l a v cells q : Nat} (small : a ≤ l)
    (size : cells ≤ q*(l+1)^5) (render : v ≤ a + 68 + 168*cells) :
    v ≤ space q * (l+1)^5 := by
  have grow : l+1 ≤ (l+1)^5 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos l) (by decide : 1 ≤ 5)
  rw [space,Nat.add_mul,Nat.mul_assoc 168]
  omega

variable {S I : Type} {rank : S → Nat} {n : Nat}
    [DecidableEq S] [DecidableEq I] (s : Signature rank)
    (U : Fin n → Prop) [DecidablePred U] (mono : Monadic.Mono rank)
    (alphabet : List S) (is : List I) (D C : I → Constraint rank (Fin n))
    (a b : Letter rank)

/-- The first compiler returns a dependent pair of an index bound
    and a word system at that bound. Feed its computed value straight
    to the second compiler and add the two meter readings. -/
def execute : Instance rank × Nat :=
  let q := Front.execute U mono alphabet is D C a b
  let r := fast s q.1.2
  (r.result,q.2+r.ticks)

theorem execute_eq :
    (execute s U mono alphabet is D C a b).1 =
      fixed s (Direct.many U mono alphabet is D C a b) := by
  simp only [execute,Front.execute]
  rw [(Front.run U mono alphabet is D C a b).correct]
  exact (fast s (Direct.many U mono alphabet is D C a b)).correct

private theorem front_resources :
    let l := Direct.size alphabet is D C
    let q := Front.execute U mono alphabet is D C a b
    q.2 ≤ Front.total 1 * (l+1)^10 ∧
      Direct.cells q.1.2 ≤ Direct.manyBound 1 * (l+1)^5 := by
  intro l
  simp only [Front.execute]
  let r := Front.run U mono alphabet is D C a b
  refine ⟨Nat.le_trans r.bound (Front.total_degree l),?_⟩
  rw [(Front.run U mono alphabet is D C a b).correct]
  exact Direct.many_size U mono alphabet is D C a b

theorem resources :
    let l := Direct.size alphabet is D C
    let out := execute s U mono alphabet is D C a b
    out.2 ≤ total * (l+1)^10 ∧
      out.1.footprint alphabet ≤ space (Direct.manyBound 1) * (l+1)^5 := by
  let q := Front.execute U mono alphabet is D C a b
  obtain ⟨first,width⟩ := front_resources U mono alphabet is D C a b
  obtain ⟨_,output,second⟩ := measured_fast s mono alphabet q.1.2
  exact ⟨work_bound first width second,
    size_bound (by unfold Direct.size; omega) width output⟩

variable (all : ∀ x, x ∈ alphabet) (cover : ∀ i, i ∈ is)
include all cover

/-- Eliminate a prefix by two metered compilers over the original
    signature. The work bound has degree ten and the output bound
    has degree five. -/
theorem many (diff : a ≠ b) :
    let l := Direct.size alphabet is D C
    let out := execute s U mono alphabet is D C a b
    let p := out.1
    out.2 ≤ total * (l+1)^10 ∧
      p.footprint alphabet ≤ space (Direct.manyBound 1) * (l+1)^5 ∧
      (HasAnswer p.D p.C ↔ HasPrefixAnswer U D C) := by
  let q := Front.execute U mono alphabet is D C a b
  obtain ⟨_,_,source⟩ := Front.reduction U mono alphabet is D C a b
    ⟨s.base,s.a,s.g.val,s.diff⟩ all cover diff
  obtain ⟨time,output⟩ := resources s U mono alphabet is D C a b
  exact ⟨time,output,(measured_fast s mono alphabet q.1.2).1.trans source⟩

/-- The composed translation is also available as a single metered
    run, with the direct compiler followed by fixed renumbering as its
    reference expression. -/
def run :
    DAG.Run (fixed s (Direct.many U mono alphabet is D C a b))
      (total * (Direct.size alphabet is D C + 1)^10) :=
  let out := execute s U mono alphabet is D C a b
  ⟨out.1,out.2,execute_eq ..,(resources s U mono alphabet is D C a b).1⟩

variable [Subsingleton (Letter rank)]

/-- On one unary letter the translation through the unary front end
    has the same semantic effect. Only the final rendering work is
    charged here. -/
theorem single :
    let l := Direct.size alphabet is D C
    let r := fast s (Direct.single U mono alphabet is D C s.g)
    let p := r.result
    r.ticks ≤ 1503 * (Direct.singleBound 1 * (l+1)^5) + 571 ∧
      p.footprint alphabet ≤ space (Direct.singleBound 1) * (l+1)^5 ∧
      (HasAnswer p.D p.C ↔ HasPrefixAnswer U D C) := by
  have width := Direct.single_size U mono alphabet is D C s.g
  have source := Direct.prefix_single U mono alphabet is D C
    ⟨s.base,s.a,s.g.val,s.diff⟩ all cover s.g
  obtain ⟨target,output,second⟩ :=
    measured_fast s mono alphabet (Direct.single U mono alphabet is D C s.g)
  exact ⟨Nat.le_trans second (Nat.add_le_add_right (Nat.mul_le_mul_left 1503 width) 571),
    size_bound (by unfold Direct.size; omega) width output,target.trans source⟩

end JCA.LowerRun.Eliminate
