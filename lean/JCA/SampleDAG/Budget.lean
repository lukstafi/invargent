import JCA.SampleDAG.GraphRun

namespace JCA.SampleDAG
open LinearExamples
open Certificate (rebuildBound inspectionsBound)
open DAG

theorem bound_mono {n w v r N W V R : Nat}
    (hn : n ≤ N) (hw : w ≤ W) (hv : v ≤ V) (hr : r ≤ R) :
    bound n w v r ≤ bound N W V R := by
  simp only [bound,rebuildBound,inspectionsBound,height,retained]
  repeat' first | assumption | exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

theorem freshCost_mono {n k r N K R : Nat} (hn : n ≤ N) (hk : k ≤ K) (hr : r ≤ R) :
    freshCost n k r ≤ freshCost N K R := by
  simp only [freshCost,earlierCost,chainCost,closeCost,loopCost,roundCost,stepCost,
    gateCost,probeCost]
  repeat' first
    | assumption
    | exact Nat.le_refl _
    | apply scan_mono
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul

private theorem chain_mono {a b c d : Nat} (h : a ≤ b) (f : c ≤ d) :
    chainCost a c ≤ chainCost b d := Nat.succ_le_succ (Nat.add_le_add h f)

theorem work_mono {n w d c t v k r N W D C T V K R : Nat}
    (hn : n ≤ N) (hw : w ≤ W) (hd : d ≤ D) (hc : c ≤ C) (ht : t ≤ T)
    (hv : v ≤ V) (hk : k ≤ K) (hr : r ≤ R) :
    work n w d c t v k r ≤ work N W D C T V K R :=
  chain_mono (chain_mono (freshCost_mono hn hk hr)
    (graphCost_mono (Nat.add_le_add hw hk) hd hc hr))
    (scan_mono ht (graphCost_mono (Nat.add_le_add hk hv) hn (Nat.le_refl _) hr))

/-- The first scan totals the node counts of the examples. Allow
    64 arithmetic and branching steps for the two header checks,
    including evaluation of the fixed expression for the gate cap. -/
def budget (n w d c t v r : Nat) :=
  t+1 + 64 + work n w d c t v (bound n w v r) r

theorem budget_mono {n w d c t v r N W D C T V R : Nat}
    (hn : n ≤ N) (hw : w ≤ W) (hd : d ≤ D) (hc : c ≤ C) (ht : t ≤ T)
    (hv : v ≤ V) (hr : r ≤ R) :
    budget n w d c t v r ≤ budget N W D C T V R :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.succ_le_succ ht) _)
    (work_mono hn hw hd hc ht hv (bound_mono hn hw hv hr) hr)

def cap (l : Nat) := bound l l l l
def polynomial (l : Nat) := budget l l l l l l l

variable {S : Type} {rank : S → Nat} {n w : Nat}

def size (Q : Problem rank n w) (rows : List (Sample rank n)) (r : Nat) :=
  n + w + Q.assumptions.length + Q.goals.length + rows.length + mass rows + r

theorem budget_le (Q : Problem rank n w) (rows : List (Sample rank n)) (r : Nat) :
    budget n w Q.assumptions.length Q.goals.length rows.length (mass rows) r ≤
      polynomial (size Q rows r) := by
  unfold size polynomial
  apply budget_mono <;> omega

end JCA.SampleDAG
