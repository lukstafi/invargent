import JCA.FixedSamples.Rounds

namespace JCA.FixedSamples.Meter
open DAG

variable {A V S : Type} {m n k : Nat}

def any (p : A → Bool) (xs : List A) (visit : ∀ x ∈ xs, DAG.Run (p x) k) :
    DAG.Run (xs.any p) (scanCost xs.length k) :=
  match xs with
  | [] => (DAG.Run.unit false).weaken (by simp [scanCost])
  | x :: rest =>
    ((visit x (.head _)).disj (any p rest (fun y mem => visit y (.tail _ mem)))).change
      List.any_cons.symm |>.weaken (by simp only [List.length_cons,scan_succ,Nat.le_refl])

def edgesCost (p : Nat) := p^2 + scanCost (p^2) (probeCost (endSize p))

def edgesRun [DecidableEq V] (vs : Space V) (side : Pair V → Endpoints V)
    (r : List (Endpoints V)) (bound : r.length ≤ endSize vs.list.length) :
    DAG.Run (edges vs side r) (edgesCost vs.list.length) :=
  let run := DAG.Run.filter (p := fun t => has r (side t))
    (fun t => DAG.Run.member (side t) r bound) vs.pairs.list
  ⟨run.result,vs.pairs.list.length + run.ticks,run.correct,
    Nat.add_le_add (Nat.le_of_eq vs.pairs_length) (Nat.le_trans run.bound
      (scan_mono (Nat.le_of_eq vs.pairs_length) (Nat.le_refl _)))⟩

def closureCost (q n : Nat) :=
  let first := scanCost n 1
  let many := q^2 + scanCost (q^2) 1
  let second := scanCost n (probeCost n + probeCost n + 1)
  setup n + (first + (many + second + 1) + 1)

variable [DecidableEq S]
attribute [local instance] tupleEq

def closureRun (ss : Space S) (D C : Links (Column S m))
    (left : D.length ≤ n) (right : C.length ≤ n) :
    DAG.Run (check ss D C) (closureCost ss.list.length n) :=
  let below := (DAG.Run.all (p := fun e => decide (low e.1 = low e.2))
    (fun _ => DAG.Run.unit _) D).weaken (scan_mono left (Nat.le_refl _))
  let raw := DAG.Run.any (p := fun e => decide (e.1 ≠ e.2)) (fun _ => DAG.Run.unit _) ss.pairs.list
  let two : DAG.Run (!multiple ss) (ss.list.length^2 + scanCost (ss.list.length^2) 1) :=
    ⟨!raw.result,ss.pairs.list.length + raw.ticks,by rw [raw.correct]; rfl,
      Nat.add_le_add (Nat.le_of_eq ss.pairs_length) (Nat.le_trans raw.bound
        (scan_mono (Nat.le_of_eq ss.pairs_length) (Nat.le_refl _)))⟩
  let labels := (prepare D).raise left
  let above := (DAG.Run.all
    (p := fun e => decide (partition D e.1 = partition D e.2))
    (fun e => (labels.ask e.1).both (labels.ask e.2) (fun x y => decide (x = y))) C).weaken
      (scan_mono right (Nat.le_refl _))
  let run := below.conj (two.disj above)
  ⟨run.result,labels.ticks+run.ticks,run.correct,Nat.add_le_add labels.bound run.bound⟩

def testCost (q p : Nat) := edgesCost p + edgesCost p + closureCost q (p^2)

def testRun (ss : Space S) (vs : Space (Column S m)) (r : List (Endpoints (Column S m)))
    (bound : r.length ≤ endSize vs.list.length) :
    DAG.Run (test ss vs r) (testCost ss.list.length vs.list.length) :=
  let d := edgesRun vs Sum.inl r bound
  let c := edgesRun vs Sum.inr r bound
  have size (side) : (edges vs side r).length ≤ vs.list.length^2 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq vs.pairs_length)
  let pass := closureRun ss d.result c.result
    (d.correct.symm ▸ size _) (c.correct.symm ▸ size _)
  ⟨pass.result,d.ticks+c.ticks+pass.ticks,by rw [pass.correct,d.correct,c.correct]; rfl,
    Nat.add_le_add (Nat.add_le_add d.bound c.bound) pass.bound⟩

end JCA.FixedSamples.Meter
