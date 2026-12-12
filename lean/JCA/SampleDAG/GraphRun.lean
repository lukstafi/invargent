import JCA.SampleDAG.PrefixRun

namespace JCA.SampleDAG
open DAG

variable {S : Type} {rank : S → Nat} {n m k w r : Nat}

/-- Enumerate the joined addresses and their ordered pairs. Each edge
    pays for relabeling and for measuring the edge list. -/
def setup (s d c : Nat) := s + s^2 + 2*(d+c) + 1

def graphCost (s d c r : Nat) := setup s d c + verifyCost s d c r

theorem graphCost_mono {s d c r s' d' c' r' : Nat}
    (hs : s ≤ s') (hd : d ≤ d') (hc : c ≤ c') (hr : r ≤ r') :
    graphCost s d c r ≤ graphCost s' d' c' r' := by
  simp only [graphCost,setup,verifyCost,legalCost,acyclicCost,readyCost,tableCost,fireCost,
    chainCost,gateCost,closeCost,loopCost,roundCost,stepCost,probeCost]
  repeat' first
    | assumption
    | exact Nat.le_refl _
    | apply scan_mono
    | apply Nat.add_le_add
    | apply Nat.mul_le_mul
    | apply Nat.pow_le_pow_left

def work (n w d c t v k r : Nat) :=
  chainCost (chainCost (freshCost n k r) (graphCost (w+k) d c r))
    (scanCost t (graphCost (k+v) n 0 r))

variable [DecidableEq S] (arity : ∀ g, rank g ≤ r) (B : Scheme rank n m k)

def implicationRun (Q : Problem rank n w) :
    DAG.Run (implication Q B) (graphCost (w+k) Q.assumptions.length Q.goals.length r) :=
  let t := (splice Q B).verifyRun arity (left k Q.assumptions) (left k Q.goals)
  ⟨t.result,setup (w+k) Q.assumptions.length Q.goals.length + t.ticks,t.correct,
    Nat.add_le_add_left (by simpa [splice,left] using t.bound) _⟩

def matchRun (E : Sample rank n) :
    DAG.Run (matchesRow B E.data) (graphCost (k+E.size) n 0 r) :=
  let t := (combined B E.data).verifyRun arity (alignment B E.data) []
  ⟨t.result,setup (k+E.size) n 0 + t.ticks,t.correct,
    Nat.add_le_add_left (by simpa [combined,alignment] using t.bound) _⟩

/-- Each row starts a new saturation. The proof bounds the cost of a
    row by the total mass without making the program measure suffixes. -/
def rowsRun : (rows : List (Sample rank n)) →
    DAG.Run (rows.all fun E => matchesRow B E.data)
      (scanCost rows.length (graphCost (k + mass rows) n 0 r))
  | [] => (Run.unit true).weaken (by simp [scanCost])
  | E :: es =>
    ((matchRun arity B E).conj (rowsRun es)).change (by rw [List.all_cons]) |>.weaken (by
      rw [List.length_cons,scan_succ]
      simp only [mass,List.map_cons,List.sum_cons]
      apply Nat.add_le_add_right
      apply Nat.add_le_add
      · exact graphCost_mono (by omega) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      · exact scan_mono (Nat.le_refl _)
          (graphCost_mono (by omega) (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)))

@[nospecialize] def run (u : Mask n) (Q : Problem rank n w) (rows : List (Sample rank n)) :
    DAG.Run (check u Q rows B)
      (work n w Q.assumptions.length Q.goals.length rows.length (mass rows) k r) :=
  ((B.freshRun arity u).conj (implicationRun arity B Q)).conj (rowsRun arity B rows)

end JCA.SampleDAG
