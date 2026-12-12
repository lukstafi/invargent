import JCA.FixedSamples.Fold
import JCA.DAG.EqualityRun

namespace JCA.FixedSamples.Meter
open DAG

variable {A : Type} [DecidableEq A] {n : Nat}

def setup (n : Nat) := scanCost n (probeCost n + probeCost n)

theorem setup_mono {m : Nat} (le : n ≤ m) : setup n ≤ setup m :=
  let h := scan_mono le (Nat.le_refl 1)
  scan_mono le (Nat.add_le_add h h)

/-- Two representative lookups at construction time per edge.
    Each subsequent query follows the stack of renamings once. -/
structure Prepared (p : A → A) (n : Nat) where
  ask : ∀ x, DAG.Run (p x) (probeCost n)
  ticks : Nat
  bound : ticks ≤ setup n

private theorem add_two {k t : Nat} (h : t ≤ probeCost k) : t+2 ≤ probeCost (k+1) := by
  simp only [probeCost,scan_succ] at h ⊢
  omega

def prepare : (E : Links A) → Prepared (partition E) E.length
  | [] => ⟨fun x => DAG.Run.unit x,1,Nat.le_refl _⟩
  | (a,b) :: E =>
    let old := prepare E
    let left := old.ask a
    let right := old.ask b
    let query := fun x =>
      let prev := old.ask x
      let next := if prev.result = left.result then right.result else prev.result
      show DAG.Run (partition ((a,b)::E) x) (probeCost (E.length+1)) from
        ⟨next,prev.ticks + 2,by simp [next,partition,merge,prev.correct,left.correct,right.correct],
          add_two prev.bound⟩
    ⟨query,left.ticks + right.ticks + old.ticks + 1,by
      have le := Nat.le_succ E.length
      have probe := scan_mono le (Nat.le_refl 1)
      rw [List.length_cons,setup,scan_succ]
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.le_trans (Nat.add_le_add left.bound right.bound) (Nat.add_le_add probe probe))
        (Nat.le_trans old.bound (scan_mono (Nat.le_refl _) (Nat.add_le_add probe probe)))) _⟩

def Prepared.raise {p : A → A} {m : Nat} (r : Prepared p n) (le : n ≤ m) : Prepared p m :=
  ⟨fun x => (r.ask x).weaken (scan_mono le (Nat.le_refl _)),r.ticks,Nat.le_trans r.bound (setup_mono le)⟩

def filterCost (n k : Nat) := scanCost n (probeCost k + probeCost k + 3)

def blockRun (xs : Programs.Roster A) {d h : A → A} (dl : Prepared d n) (hl : Prepared h n)
    (a b : A) : DAG.Run (block xs d h a b) (filterCost xs.items.length n) :=
  let pair := fun x => (hl.ask x).both (dl.ask x) (fun y z => decide (y = a ∧ z = b))
  DAG.Run.filter (p := fun x => decide (h x = a ∧ d x = b))
    (fun x => (pair x).visit.visit) xs.items

end JCA.FixedSamples.Meter
