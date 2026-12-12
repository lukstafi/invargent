import JCA.FixedSamples.Work

namespace JCA.FixedSamples.Meter
open DAG

variable {T V : Type} [DecidableEq T] {n k b : Nat}
    (u : Space T) (event : V → T → Bool)

/-- Charge both the event test and the lookup of the old row for each
    element of the event domain. -/
def insertCost (n k : Nat) := scanCost n (k + probeCost n + 1)

def insertRun (v : V) (test : ∀ t, DAG.Run (event v t) k)
    (r : List T) (width : r.length ≤ u.list.length) :
    DAG.Run (insert u event v r) (insertCost u.list.length k) :=
  DAG.Run.filter (p := fun t => event v t || decide (t ∈ r))
    (fun t => (test t).disj (DAG.Run.member t r width)) u.list

def crossCost (n k b : Nat) :=
  scanCost b (scanCost (2^n) (insertCost n k) + 2^n)

def cross (options : List V) (tests : ∀ v ∈ options, ∀ t, DAG.Run (event v t) k)
    (size : options.length ≤ b) (table : List (List T)) (bound : Bounded u table) :
    DAG.Run (options.flatMap fun v => table.map (insert u event v)) (crossCost u.list.length k b) :=
  let loop := fun v (mem : v ∈ options) =>
    (map (insert u event v) table
      (fun r h => insertRun u event v (tests v mem) r (bound.each r h))).weaken
        (scan_mono bound.rows (Nat.le_refl _))
  let run := flatten (fun v => table.map (insert u event v)) options loop
    (fun _ _ => by rw [List.length_map]; exact bound.rows)
  run.weaken (scan_mono size (Nat.le_refl _))

def advanceCost (n k b : Nat) :=
  crossCost n k b + thinCost n (b * 2^n)

def advanceRun (options : List V) (tests : ∀ v ∈ options, ∀ t, DAG.Run (event v t) k)
    (size : options.length ≤ b) (table : List (List T)) (bound : Bounded u table) :
    DAG.Run (advance u event options table) (advanceCost u.list.length k b) :=
  let run := cross u event options tests size table bound
  run.bind Decision.distinct fun raw eq =>
    have width : ∀ r ∈ raw, r.length ≤ u.list.length := by
      rw [eq]
      intro r mem
      obtain ⟨v,_,h⟩ := List.mem_flatMap.mp mem
      obtain ⟨old,_,rfl⟩ := List.mem_map.mp h
      exact List.length_filter_le _ _
    have count : raw.length ≤ b * 2^u.list.length := by
      rw [eq,List.length_flatMap,Colouring.sum_of_map _ _ table.length
        (fun _ => List.length_map _)]
      exact Nat.mul_le_mul size bound.rows
    (thin raw width).weaken (scan_mono count (scan_mono count (Nat.le_refl _)))

end JCA.FixedSamples.Meter
