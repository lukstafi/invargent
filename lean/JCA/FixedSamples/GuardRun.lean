import JCA.FixedSamples.Guard

namespace JCA.FixedSamples.Meter
open DAG Programs LinearExamples
variable {S X B : Type} {rank : S → Nat} [DecidableEq B] {n : Nat}

def noRepeatCost (n : Nat) := scanCost n (probeCost n + 1)

def noRepeatRun : (xs : List B) → DAG.Run (noRepeat xs) (noRepeatCost xs.length)
  | [] => (DAG.Run.unit true).weaken (by simp [noRepeatCost,scanCost])
  | x::xs =>
    let present := DAG.Run.member x xs (Nat.le_succ _)
    let tail := noRepeatRun xs
    have le : probeCost xs.length ≤ probeCost (xs.length+1) :=
      scan_mono (Nat.le_succ _) (Nat.le_refl _)
    ⟨!present.result && tail.result,present.ticks+1+tail.ticks+1,
      by rw [present.correct,tail.correct,noRepeat],
      by
        simp only [List.length_cons,noRepeatCost,scan_succ]
        exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right present.bound _)
          (Nat.le_trans tail.bound (scan_mono (Nat.le_refl _) (Nat.add_le_add_right le _)))) _⟩

def independentCost (n m : Nat) := scanCost m (scanCost n (1+1) + noRepeatCost n)

def independentRun (xs : Roster X) (es : Samples rank X B) :
    DAG.Run (independent xs es) (independentCost xs.items.length es.length) :=
  let body := fun e : X → Pattern rank B =>
    let f := fun x => blank (e x)
    have le (i) : (f i).length ≤ 1 := by
      unfold f
      cases e i <;> simp [blank]
    let row := flatten f xs.items (fun _ _ => DAG.Run.unit _) (fun i _ => le i)
    row.bind noRepeat fun ys eq =>
      have len : ys.length ≤ xs.items.length := by
        rw [eq]
        have h := LinearExamples.gather xs.items f (fun _ => 1) le
        rwa [Colouring.sum_of_map _ _ 1 (fun _ => rfl),Nat.mul_one] at h
      (noRepeatRun ys).weaken
        (scan_mono len (Nat.add_le_add_right (scan_mono len (Nat.le_refl _)) _))
  DAG.Run.all (p := fun e : X → Pattern rank B => noRepeat (xs.items.flatMap fun x => blank (e x))) body es

end JCA.FixedSamples.Meter
