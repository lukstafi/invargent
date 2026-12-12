import JCA.FixedSamples.CheckRun

namespace JCA.FixedSamples.Meter
open DAG Programs

variable {A S : Type} [DecidableEq A] [DecidableEq S] {m k : Nat}
attribute [local instance] tupleEq

/-- Account for the closure tables, the creation of event domains,
    and a final check of every row, even after a success. -/
def decisionCost (l n p k q : Nat) :=
  let partitions := n + setup n + setup n
  let domains := endSize p + l * midSize p
  let body := tableCost l n p k
  let final := scanCost (2^endSize p) (testCost q p)
  partitions + domains + body + final

def decideRun (xs : Roster A) (ss : Roster S) (vs : Space (Column S m)) (D C : Links A)
    (ok : A → Column S m → Bool) (read : ∀ i v, DAG.Run (ok i v) k) :
    DAG.Run ((tables xs vs (partition D) (partition (D ++ C)) ok).any (test (space ss) vs))
      (decisionCost xs.items.length (D.length+C.length) vs.list.length k ss.items.length) :=
  let dl := (prepare D).raise (Nat.le_add_right D.length C.length)
  let hl := (prepare (D ++ C)).raise (Nat.le_of_eq (List.length_append ..))
  let rows := tableRun xs vs dl hl ok read
  have bounded : Bounded (endSpace vs) rows.result :=
    rows.correct.symm ▸ gather_bound ..
  have size : rows.result.length ≤ 2^endSize vs.list.length :=
    Nat.le_trans bounded.rows (Nat.le_of_eq (congrArg (2 ^ ·) (end_size vs)))
  let final := (any (test (space ss) vs) rows.result fun r h =>
    testRun (space ss) vs r (Nat.le_trans (bounded.each r h) (Nat.le_of_eq (end_size vs)))).weaken
    (scan_mono size (Nat.le_refl _))
  let domains := endSize vs.list.length + xs.items.length * midSize vs.list.length
  ⟨final.result,D.length+dl.ticks+hl.ticks+domains+rows.ticks+final.ticks,
    by rw [final.correct,rows.correct]; rfl,
    by
      have partition := Nat.add_le_add (Nat.add_le_add
        (Nat.le_add_right D.length C.length) dl.bound) hl.bound
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add partition (Nat.le_refl domains)) rows.bound) final.bound⟩

end JCA.FixedSamples.Meter
