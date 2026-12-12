import JCA.DAG.Scan
import JCA.DAG.Equality

namespace JCA.DAG
variable {I S X : Type} {rank : S → Nat} {r k : Nat}

/-- One head inspection in addition to the scan of argument slots. -/
def gateCost (r body : Nat) := scanCost r body + 1

@[inline] def Work.visit {α : Type} {x : Unit → α} {d : Nat} (v : Work x d) : Work x (d+1) :=
  ⟨v.result,v.ticks+1,v.correct,Nat.add_le_add_right v.bound _⟩

def chainCost (a b : Nat) := a + b + 1

def fireCost (d r k : Nat) :=
  let probe := probeCost k
  let init := chainCost (chainCost 1 (probeCost d)) probe
  let trans := scanCost k (probe + 1)
  let upward := gateCost r probe
  let downward := scanCost k (gateCost r 1)
  chainCost (chainCost (chainCost init trans) upward) downward

def tableCost (s d r : Nat) := closeCost (s^2) (fireCost d r (s^2))

variable [DecidableEq I] [DecidableEq S] [DecidableEq X]

@[inline] def hasRun (old : Edges I) (le : old.length ≤ k) (i j : I) :
    Run (has old i j) (probeCost k) :=
  (Run.member (i,j) old le).change (by apply Bool.eq_iff_iff.mpr; simp)

@[inline] def bridgeRun (old : Edges I) (le : old.length ≤ k) (i j : I) :
    Run (bridge old i j) (scanCost k (probeCost k + 1)) :=
  let test := fun p : I × I => decide (p.1 = i) && has old p.2 j
  let run : ∀ p, Run (test p) (probeCost k + 1) := fun p =>
    if h : p.1 = i then
      (hasRun old le p.2 j).visit.change (by simp [test,h])
    else (Run.unit false).change (by simp [test,h]) |>.weaken (by simp)
  (Run.any (p := test) run old).weaken (scan_mono le (Nat.le_refl _))

namespace Gate

@[inline] def togetherRun (arity : ∀ g, rank g ≤ r) (old : Edges I) (le : old.length ≤ k) :
    (p q : Gate rank X I) →
    Run (together (has old) p q) (gateCost r (probeCost k))
  | .input x, .input y =>
    (Run.unit (decide (x = y))).weaken (by simp [gateCost])
  | .node f a, .node g b =>
    if h : f = g then
      let test := fun i => (a i,b (Fin.cast (congrArg rank h) i))
      let body := fun i => hasRun old le (test i).1 (test i).2
      let scan := Run.all (p := fun i => has old (test i).1 (test i).2) body (Space.fin (rank f)).list
      scan.visit.change (by simp only [together,dif_pos h,test,has]) |>.weaken
        (Nat.add_le_add_right (scan_mono (by simpa using arity f) (Nat.le_refl _)) _)
    else
      (Run.unit false).change (by simp [together,h]) |>.weaken (by simp [gateCost])
  | .input _, .node .. | .node .., .input _ =>
    (Run.unit false).weaken (by simp [gateCost])

def descendRun (arity : ∀ g, rank g ≤ r) (x y : I) :
    (p q : Gate rank X I) → Run (descend x y p q) (gateCost r 1)
  | .node f a, .node g b =>
    if h : f = g then
      let test := fun i =>
        decide (a i = x) && decide (b (Fin.cast (congrArg rank h) i) = y)
      let scan := Run.any (p := test) (fun i => Run.unit _) (Space.fin (rank f)).list
      scan.visit.change (by simp only [descend,dif_pos h,test]) |>.weaken
        (Nat.add_le_add_right (scan_mono (by simpa using arity f) (Nat.le_refl _)) _)
    else
      (Run.unit false).change (by simp [descend,h]) |>.weaken (by simp [gateCost])
  | .input _, _ | .node .., .input _ =>
    (Run.unit false).weaken (by simp [gateCost])

end Gate

namespace Graph
variable (G : Graph rank X I) (arity : ∀ g, rank g ≤ r) (D : Edges I)

/-- Bound the local test by the actual table lengths first. Keeping
    this function separate lets callers weaken that bound in a proof,
    without passing either length to the test at runtime. -/
@[nospecialize, noinline] private def exactFire (G : Graph rank X I)
    (arity : ∀ g, rank g ≤ r) (D old : Edges I) (e : I × I) :
    Run (G.fire D old e) (fireCost D.length r old.length) :=
  have le := Nat.le_refl old.length
  let (i,j) := e
  let start := ((Run.unit (decide (i = j))).disj
    (hasRun D (Nat.le_refl _) i j)).disj (hasRun old le j i)
  let mid := bridgeRun old le i j
  let up := Gate.togetherRun arity old le (G.read i) (G.read j)
  let down := Run.any (p := fun p : I × I => Gate.descend i j (G.read p.1) (G.read p.2))
    (fun p => Gate.descendRun arity i j (G.read p.1) (G.read p.2)) old
  ((start.disj mid).disj up).disj down

@[inline] def fireRun (G : Graph rank X I) (arity : ∀ g, rank g ≤ r) (D old : Edges I)
    (le : old.length ≤ k) (e : I × I) :
    Run (G.fire D old e) (fireCost D.length r k) :=
  (G.exactFire arity D old e).weaken (by
    simp only [fireCost,chainCost,gateCost,probeCost]
    repeat' first | assumption | exact Nat.le_refl _ | apply scan_mono | apply Nat.add_le_add)

def tableRun (G : Graph rank X I) (arity : ∀ g, rank g ≤ r) (D : Edges I) :
    Run (G.table D) (tableCost G.space.list.length D.length r) :=
  (G.space.pairs.closeRun (G.fire D) (fun old le i => G.fireRun arity D old le i)).weaken
    (by simp [tableCost])

theorem table_length :
    (G.table D).length ≤ G.space.list.length^2 := by
  simpa only [Space.pairs_length] using G.space.pairs.length_close (G.fire D)

end Graph
end JCA.DAG
