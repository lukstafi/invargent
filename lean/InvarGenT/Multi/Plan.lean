import InvarGenT.Multi.Cover
import InvarGenT.Multi.Projection

namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

abbrev Plan (p : Order) := Direction × List (Cell p)

def oriented : Direction → System (Cell p)
  | .low => D.system
  | .high => D.system.dual

def Valid (q : Plan p) :=
  ∀ a, ((D.oriented q.1).pin q.2 a).horn

theorem valid_iff (q : Plan p) : D.Valid q ↔ Hits q.2 (D.oriented q.1).graph := by
  simp only [Valid,System.horn_iff_hits,forall_const]

def projectedSystem : Direction → System (Cell p)
  | .low => D.sparse
  | .high => D.sparse.dual

theorem valid_sparse (q : Plan p) :
    D.Valid q ↔ Hits q.2 (D.projectedSystem q.1).graph := by
  rw [valid_iff]
  obtain ⟨d,xs⟩ := q
  cases d <;>
    simp only [oriented,projectedSystem,Hits,System.graph,System.dual,List.forall_mem_flatMap,
      List.forall_mem_map,same_rules]

def tryPlan (k : Nat) : Option (Plan p) :=
  match Cover.find k D.sparse.graph with
  | some xs => some (.low,xs)
  | none => (fun xs => (.high,xs)) <$> Cover.find k D.sparse.dual.graph

theorem tryPlan_sound {k : Nat} {q : Plan p} (yes : D.tryPlan k = some q) :
    D.Valid q ∧ q.2.length ≤ k := by
  rw [valid_sparse]
  rw [tryPlan] at yes
  split at yes
  · rename_i xs found
    cases yes
    exact Cover.sound found
  · obtain ⟨_,found,rfl⟩ := Option.map_eq_some.mp yes
    exact Cover.sound found

theorem tryPlan_complete {k : Nat} {q : Plan p} (h : D.Valid q) (small : q.2.length ≤ k) :
    (D.tryPlan k).isSome := by
  have win := Cover.complete ((D.valid_sparse _).mp h) small
  rw [tryPlan]
  split
  · rfl
  · rename_i none
    rw [Option.isSome_map]
    obtain ⟨d,xs⟩ := q
    cases d with
    | low =>
      change (Cover.find k D.sparse.graph).isSome at win
      rw [none] at win
      contradiction
    | high => exact win

/-- Iterative deepening across both orientations. -/
def plan : Nat → Option (Plan p)
  | 0 => D.tryPlan 0
  | n+1 =>
    match plan n with
    | none => D.tryPlan (n+1)
    | some q => some q

theorem plan_complete {k : Nat} {q : Plan p} (h : D.Valid q) (small : q.2.length ≤ k) :
    (D.plan k).isSome := by
  cases k with
  | zero => exact D.tryPlan_complete h small
  | succ k => rw [plan]; split; exact D.tryPlan_complete h small; rfl

theorem plan_sound {k : Nat} {q : Plan p} (yes : D.plan k = some q) :
    D.Valid q ∧ q.2.length ≤ k ∧ ∀ w, D.Valid w → q.2.length ≤ w.2.length := by
  induction k with
  | zero =>
    obtain ⟨ok,le⟩ := D.tryPlan_sound (k:=0) yes
    exact ⟨ok,le,fun _ _ => Nat.le_trans le (Nat.zero_le _)⟩
  | succ n ih =>
    rw [plan] at yes
    split at yes
    · rename_i none
      obtain ⟨ok,le⟩ := D.tryPlan_sound yes
      refine ⟨ok,le,fun w valid => ?_⟩
      by_cases small : w.2.length ≤ n
      · have hit := D.plan_complete valid small
        rw [none] at hit
        contradiction
      · omega
    · rename_i w eq
      cases yes
      obtain ⟨ok,le,min⟩ := ih eq
      exact ⟨ok,Nat.le_succ_of_le le,min⟩

theorem plan_visits {k : Nat} {q : Plan p} (yes : D.plan k = some q) :
    (D.projectedSystem q.1).pinnedVisits D.projectedCells q.2 ≤
      2^q.2.length * ((System.residual D.projectedCells q.2).length + 1) :=
  System.pinned_bound ((D.valid_sparse _).mp (D.plan_sound yes).1) D.projectedCells

end InvarGenT.Lattice.Multi.Task
