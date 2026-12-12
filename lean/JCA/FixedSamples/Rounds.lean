import JCA.FixedSamples.Prepare

namespace JCA.FixedSamples.Meter
open DAG Programs

variable {A V : Type} [DecidableEq A] [DecidableEq V] {n k : Nat}
    (xs : Roster A) (vs : Space V) {d h : A → A}
    (dl : Prepared d n) (hl : Prepared h n) (ok : A → V → Bool)
    (read : ∀ x v, DAG.Run (ok x v) k)

def fineCost (l n p k : Nat) :=
  filterCost l n + foldCost l p (scanCost p k) 1 p

def midSize (p : Nat) := p + p^2
def endSize (p : Nat) := p^2 + p^2

def middleCost (l n p k : Nat) :=
  foldCost l (midSize p) (fineCost l n p k) (closeCost p) (2^p)

def tableCost (l n p k : Nat) :=
  foldCost l (endSize p) (middleCost l n p k) (closeCost (midSize p)) (2^midSize p)

omit [DecidableEq V] in
theorem mid_size (vs : Space V) : (midSpace vs).list.length = midSize vs.list.length := by
  simp [midSpace,midSize]

omit [DecidableEq V] in
theorem end_size (vs : Space V) : (endSpace vs).list.length = endSize vs.list.length := by
  simp [endSpace,endSize]

def fineRun (a b : A) :
    DAG.Run (fine xs vs d h ok a b) (fineCost xs.items.length n vs.list.length k) :=
  let offered := fun i => DAG.Run.filter (p := ok i) (read i) vs.list
  let work := blockRun xs dl hl a b
  work.bind (gather vs (offer vs ok) mark) fun scope eq =>
    have le : scope.length ≤ xs.items.length := eq.symm ▸ List.length_filter_le ..
    (fold vs (offer vs ok) mark offered (fun _ => List.length_filter_le ..)
      (fun _ _ _ _ => DAG.Run.unit _) scope).weaken (scan_mono le (Nat.le_refl _))

def middleRun (a : A) :
    DAG.Run (middle xs vs d h ok a) (middleCost xs.items.length n vs.list.length k) :=
  let step := fineRun xs vs dl hl ok read a
  let width := (widths xs vs d h ok).2.1 a
  let tests := fun b r (mem : r ∈ fine xs vs d h ok a b) =>
    have bounded : Bounded vs (fine xs vs d h ok a b) := gather_bound ..
    withinRun r (bounded.each r mem)
  (fold (midSpace vs) _ within step width tests xs.items).weaken
    (by rw [mid_size]; exact Nat.le_refl _)

def tableRun :
    DAG.Run (tables xs vs d h ok) (tableCost xs.items.length n vs.list.length k) :=
  let step := middleRun xs vs dl hl ok read
  have width : ∀ a, (middle xs vs d h ok a).length ≤ 2^midSize vs.list.length :=
    (widths xs vs d h ok).2.2.1
  let tests := fun a r (mem : r ∈ middle xs vs d h ok a) =>
    have bounded : Bounded (midSpace vs) (middle xs vs d h ok a) := gather_bound ..
    finishRun r (show r.length ≤ midSize vs.list.length from
      Nat.le_trans (bounded.each r mem) (Nat.le_of_eq (mid_size vs)))
  (fold (endSpace vs) _ finish step width tests xs.items).weaken
    (by rw [end_size]; exact Nat.le_refl _)

end JCA.FixedSamples.Meter
