import JCA.FixedSamples.Advance

namespace JCA.FixedSamples.Meter
open DAG

variable {I T V : Type} [DecidableEq T] {n k b : Nat}
    (u : Space T) (choices : I → List V) (event : V → T → Bool)

def foldCost (count size n k b : Nat) :=
  scanCost count (n + advanceCost size k b)

/-- Read the options for one item, combine with the suffix table and
    discard duplicate rows. The recursion carries the computed table.
    The reference computation occurs only in proofs. -/
def fold (options : ∀ i, DAG.Run (choices i) n) (cap : ∀ i, (choices i).length ≤ b)
    (test : ∀ i v, v ∈ choices i → ∀ t, DAG.Run (event v t) k)
    (xs : List I) : DAG.Run (gather u choices event xs) (foldCost xs.length u.list.length n k b) :=
  match xs with
  | [] => (DAG.Run.unit [[]]).weaken (by simp [foldCost,scanCost])
  | i :: tail =>
    let one := options i
    let rest := fold options cap test tail
    let work := advanceRun u event one.result (fun v h => test i v (one.correct ▸ h))
      (show one.result.length ≤ b from one.correct.symm ▸ cap i)
      rest.result (rest.correct.symm ▸ gather_bound u event choices tail)
    ⟨work.result,one.ticks + work.ticks + rest.ticks + 1,
      by rw [work.correct,one.correct,rest.correct,gather],
      by
        simp only [foldCost,List.length_cons,scan_succ]
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add one.bound work.bound) rest.bound) _⟩

variable [DecidableEq V]

def closeCost (k : Nat) := probeCost k + probeCost k + 1

def withinRun (r : List V) (h : r.length ≤ k) : (t : Mid V) →
    DAG.Run (within r t) (closeCost k)
  | .inl v => (DAG.Run.member v r h).weaken (by unfold closeCost; omega)
  | .inr (v,w) => (DAG.Run.member v r h).conj (DAG.Run.member w r h)

def finishRun (r : List (Mid V)) (h : r.length ≤ k) : (t : Endpoints V) →
    DAG.Run (finish r t) (closeCost k)
  | .inl p => (DAG.Run.member (I := Mid V) (.inr p) r h).weaken (by unfold closeCost; omega)
  | .inr (v,w) =>
    (DAG.Run.member (I := Mid V) (.inl v) r h).conj (DAG.Run.member (I := Mid V) (.inl w) r h)

end JCA.FixedSamples.Meter
