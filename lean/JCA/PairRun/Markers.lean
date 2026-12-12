import JCA.PairRun.Head

namespace JCA.PairRun
open PairWords
open Words (Signature Letter Gate step)
open Groups (width Port ports)
open GroupRun (stride width_bound)
variable {S A : Type} {rank : S → Nat} {n m k : Nat} (s : Signature rank) (b : Letter rank)
    (gs : Fin k → Gate A (Fin m))

def pick (z o v : Term rank n) (j : Nat) :=
  if j = 0 then z else if j = 1 then o else step s.g (step b v)

theorem pick_eq (i : Group m k) (j : Nat) :
    pick s b (head s b i (desc gs i 0)) (head s b i (desc gs i 1))
      (Pattern.lift (core s b (i.val+1) j)) j = head s b i (desc gs i j) := by
  by_cases zero : j = 0
  · subst j; rfl
  by_cases one : j = 1
  · subst j; rfl
  rw [pick,if_neg zero,if_neg one,long gs i j (by omega),head,value,fixed,tail_eq]
  rfl

/-- Keep the suffix after the initial gb. At every port the next
    suffix adds one unary node and retains its predecessor. -/
def push (i : Fin n) (z o : Term rank n) (j : Port i) (t : Term rank n × Page rank n) :=
  (step s.g t.1,(⟨var (.h i j),pick s b z o t.1 j.val⟩ : Eqn rank _) :: t.2)

theorem push_list (i : Group m k) (tail : Page rank (extent m k)) (u) (h : u ≤ width i + 1) :
    GroupRun.Loop.iterate (push s b i (head s b i (desc gs i 0)) (head s b i (desc gs i 1)))
      (Pattern.lift (core s b (i.val+1) 0),tail) u h =
      (Pattern.lift (core s b (i.val+1) u),
        (LowerRun.descend (width i+1) u h).map (fun j => number (marker s b gs i j)) ++ tail) := by
  induction u with
  | zero => rw [GroupRun.Loop.iterate]; rfl
  | succ u ih =>
    rw [GroupRun.Loop.iterate,ih,core_step]
    simp only [LowerRun.descend,List.map_cons,List.cons_append,push,pick_eq,marker_eq]
    rfl

def markerCost (n : Nat) := 30*n + 250 + GroupRun.Loop.budget (stride n) 40

def groupRun (i : Group m k) (tail : Page rank (extent m k)) :
    DAG.Run ((LowerRun.indices (width i+1)).map (fun j => number (marker s b gs i j)) ++ tail)
      (markerCost (extent m k)) :=
  let z := firstRun s b gs i 0 (by decide)
  let o := firstRun s b gs i 1 (by decide)
  let v := coreRun (X := Fin (count (extent m k))) s b (i.val+1) 0
  let stepper := push s b i z.result o.result
  let r := GroupRun.Loop.run stepper (v.result,tail) (d := 40)
    (fun j t => ⟨stepper j t,40,rfl,Nat.le_refl _⟩)
  ⟨r.result.2,z.ticks+o.ticks+v.ticks+r.ticks+14,
    by
      rw [r.correct]
      unfold stepper
      rw [z.correct,o.correct,v.correct,push_list]
      rfl,
    by
      have := z.bound
      have := o.bound
      have := v.bound
      have := i.isLt
      have := Nat.le_trans r.bound (GroupRun.Loop.mono (width_bound i) (Nat.le_refl _))
      unfold markerCost
      omega⟩

def markersRun (tail : Page rank (extent m k)) :
    DAG.Run (indexed (ports (marker s b gs)) ++ tail)
      (GroupRun.Loop.budget (extent m k) (markerCost (extent m k))) :=
  let r := GroupRun.Loop.flatOnto (fun i =>
    (LowerRun.indices (width i+1)).map (fun j => number (marker s b gs i j)))
    (groupRun s b gs) tail
  r.change (by simp [indexed,ports,List.map_flatMap,Function.comp_def])

end JCA.PairRun
