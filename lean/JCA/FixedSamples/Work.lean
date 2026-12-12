import JCA.FixedSamples.Width
import JCA.DAG.Scan

namespace JCA.FixedSamples.Meter
open DAG

variable {A B : Type} {k n : Nat}

def map (f : A → B) (xs : List A) (visit : ∀ a ∈ xs, DAG.Run (f a) k) :
    DAG.Run (xs.map f) (scanCost xs.length k) :=
  match xs with
  | [] => (DAG.Run.unit []).weaken (by simp [scanCost])
  | a :: tail =>
    ((visit a (.head _)).both (map f tail (fun b h => visit b (.tail _ h))) List.cons).weaken
      (by rw [List.length_cons,scan_succ]; exact Nat.le_refl _)

def flatten (f : A → List B) (xs : List A) (visit : ∀ a ∈ xs, DAG.Run (f a) k)
    (short : ∀ a ∈ xs, (f a).length ≤ n) :
    DAG.Run (xs.flatMap f) (scanCost xs.length (k+n)) :=
  match xs with
  | [] => (DAG.Run.unit []).weaken (by simp [scanCost])
  | a :: tail =>
    let first := visit a (.head _)
    let rest := flatten f tail (fun b h => visit b (.tail _ h)) (fun b h => short b (.tail _ h))
    have size : first.result.length ≤ n := first.correct.symm ▸ short a (.head _)
    ⟨first.result ++ rest.result,
      first.ticks + first.result.length + rest.ticks + 1,
      by rw [first.correct,rest.correct,List.flatMap_cons],
      by
        rw [List.length_cons,scan_succ]
        exact Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add first.bound size) rest.bound) _⟩

variable [DecidableEq A]

def rowTest (x : List A) (xs : List (List A)) (width : x.length ≤ k) :
    DAG.Run (decide (x ∈ xs)) (scanCost xs.length (probeCost k)) :=
  (DAG.Run.any (p := fun y => decide (x = y))
    (fun y => (DAG.Run.same x y).weaken (scan_mono width (Nat.le_refl _))) xs).change
    (by apply Bool.eq_iff_iff.mpr; simp)

def thinCost (k m : Nat) := scanCost m (scanCost m (probeCost k))

def thin (xs : List (List A)) (width : ∀ x ∈ xs, x.length ≤ k) :
    DAG.Run (Decision.distinct xs) (thinCost k xs.length) :=
  match xs with
  | [] => (DAG.Run.unit []).weaken (by simp [thinCost,scanCost])
  | x :: tail =>
    let test := rowTest x tail (width x (.head _))
    let keep := thin tail (fun y h => width y (.tail _ h))
    (test.both keep (fun found ys => if found then ys else x :: ys)).change
      (by simp [Decision.distinct]) |>.weaken (by
        unfold thinCost
        have h : scanCost tail.length (probeCost k) ≤
            scanCost (x::tail).length (probeCost k) :=
          scan_mono (by simp) (Nat.le_refl _)
        have inc := scan_mono (Nat.le_refl tail.length) h
        rw [List.length_cons,scan_succ]
        exact Nat.add_le_add_right (Nat.add_le_add h inc) _)

end JCA.FixedSamples.Meter
