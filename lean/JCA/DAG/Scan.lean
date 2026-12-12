import JCA.DAG.Meter
import JCA.DAG.Saturation

namespace JCA.DAG
variable {I : Type} [DecidableEq I] {d k : Nat}

def probeCost (size : Nat) := scanCost size 1

namespace Run

@[inline] def member (i : I) (xs : List I) (le : xs.length ≤ k) :
    Run (decide (i ∈ xs)) (probeCost k) :=
  (any (p := fun j => decide (i = j)) (fun j => unit _) xs).change
    (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken (scan_mono le (Nat.le_refl _))

def same : (xs ys : List I) → Run (decide (xs = ys)) (probeCost xs.length)
  | [], [] => unit true
  | [], _::_ => unit false
  | _::_, [] => (unit false).weaken (by simp [probeCost,scanCost])
  | a::xs, b::ys =>
    ((unit (decide (a = b))).conj (same xs ys)).change
      (by apply Bool.eq_iff_iff.mpr; simp) |>.weaken
      (by simp only [List.length_cons,probeCost,scan_succ,Nat.le_refl])

end Run

def stepCost (size d : Nat) := scanCost size (probeCost size + d + 1)
def roundCost (size d : Nat) := stepCost size d + (probeCost size + 1)
def loopCost (size d fuel : Nat) := fuel * roundCost size d + 1
def closeCost (size d : Nat) := loopCost size d size

namespace Space
variable (u : Space I) (fire : List I → I → Bool)
  (fireRun : ∀ old : List I, old.length ≤ u.list.length → ∀ i, Run (fire old i) d)

theorem length_step (old : List I) : (u.step fire old).length ≤ u.list.length :=
  List.length_filter_le ..

theorem length_close : (u.close fire).length ≤ u.list.length := by
  rw [close_eq]
  suffices ∀ k, (u.iterate fire k).length ≤ u.list.length from this _
  rintro (_|k)
  · simp [iterate]
  · exact u.length_step fire _

@[inline] def stepRun (old : List I) (le : old.length ≤ u.list.length) :
    Run (u.step fire old) (stepCost u.list.length d) :=
  Run.filter (p := fun i => decide (i ∈ old) || fire old i)
    (fun i => (Run.member i old le).disj (fireRun old le i)) u.list

def loopRun : (fuel : Nat) → (old : List I) → old.length ≤ u.list.length →
    Run (u.loop fire fuel old) (loopCost u.list.length d fuel)
  | 0, old, _ => ((Run.unit old).change (by rw [loop])).weaken (by simp [loopCost])
  | fuel+1, old, le =>
    let scan := u.stepRun fire fireRun old le
    let body := fun ys => if ys = old then old else u.loop fire fuel ys
    let again := scan.bind body fun ys eq =>
      have bound : ys.length ≤ u.list.length := eq ▸ u.length_step fire old
      let test := (Run.same ys old).weaken (scan_mono bound (Nat.le_refl _))
      test.branch (fun _ => (Run.unit old).weaken (by simp [loopCost]))
        (fun _ => loopRun fuel ys bound)
    again.change (by rw [loop]) |>.weaken
      (by simp only [loopCost,Nat.succ_mul,roundCost,probeCost]; omega)

private abbrev Outcome (u : Space I) := {p : List I × Nat // p.1.length ≤ u.list.length}

@[macro_inline] private def measuredStep (old : List I) (le : old.length ≤ u.list.length) :
    Outcome u :=
  let s := u.stepRun fire fireRun old le
  ⟨(s.result,s.ticks),s.correct.symm ▸ u.length_step fire old⟩

/-- The domain itself supplies one token per possible round. A token
    is consumed only after a change, so there is no initial length pass.
    The worker receives the metered step without its cost index. -/
@[nospecialize] private def rounds
    (advance : ∀ old : List I, old.length ≤ u.list.length → Outcome u) :
    List I → (old : List I) → old.length ≤ u.list.length → List I × Nat
  | [], old, _ => (old,1)
  | _::fuel, old, le =>
    let s := advance old le
    let test := Run.same s.val.1 old
    let tail := if test.result then (old,1) else rounds advance fuel s.val.1 s.property
    (tail.1,s.val.2 + (test.ticks + 1 + tail.2))

private theorem rounds_eq (fuel old : List I) (le : old.length ≤ u.list.length) :
    u.rounds (u.measuredStep fire fireRun) fuel old le =
      let r := u.loopRun fire fireRun fuel.length old le
      (r.result,r.ticks) := by
  induction fuel generalizing old with
  | nil => rfl
  | cons _ fuel ih =>
    simp only [List.length_cons,rounds,ih,loopRun,measuredStep,Work.change,
      Work.weaken,Work.bind,Work.branch,Run.unit]
    split <;> rfl

@[inline] def closeRun : Run (u.close fire) (closeCost u.list.length d) :=
  let out := u.rounds (fun old le => u.measuredStep fire fireRun old le) u.list [] (Nat.zero_le _)
  have eq := u.rounds_eq fire fireRun u.list [] (Nat.zero_le _)
  let r := u.loopRun fire fireRun _ [] (Nat.zero_le _)
  ⟨out.1,out.2,(congrArg Prod.fst eq).trans r.correct,
    Nat.le_trans (Nat.le_of_eq (congrArg Prod.snd eq)) r.bound⟩

end Space
end JCA.DAG
