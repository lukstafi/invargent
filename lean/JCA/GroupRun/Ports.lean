import JCA.GroupRun.Power

namespace JCA.GroupRun
open Groups
open Words (Signature)

variable {S : Type} {rank : S → Nat} {n : Nat} (s : Signature rank)

inductive Basic where
  | meet | pins | agree

def simple (kind : Basic) (i : Fin n) (j : Port i) : Eqn rank (Wire n) :=
  match kind with
  | .meet => ⟨.hole (.y i j),.hole (.z i)⟩
  | .pins => ⟨.hole (.h i j),Pattern.lift s.base⟩
  | .agree => ⟨.hole (.y i j),.hole (.y i 0)⟩

/-- Two bounded coordinate calculations, two leaves, and one equation.
    The only constant in these templates is the nullary constructor. -/
private def field (kind : Basic) (i : Fin n) (j : Port i) :
    DAG.Run (number (simple s kind i j)) 40 :=
  ⟨number (simple s kind i j),40,rfl,Nat.le_refl _⟩

def basicCost (n : Nat) := Loop.budget n (Loop.budget (stride n) 41 + 8)

def basicRun (n : Nat) (kind : Basic) (tail : Page rank n) :
    DAG.Run (lift (ports (n := n) (simple s kind)) ++ tail) (basicCost n) :=
  let f := fun i : Fin n => (LowerRun.indices (width i + 1)).map
    (fun j => number (simple s kind i j))
  let r := Loop.flatOnto f (d := Loop.budget (stride n) 41 + 8)
    (fun i t =>
      let g := Loop.mapOnto (fun j => number (simple s kind i j)) (field s kind i) t
      (LowerRun.Meter.step g id 8).weaken
        (Nat.add_le_add_right (Loop.mono (width_bound i) (Nat.le_refl _)) _)) tail
  r.change (by simp [f,ports,lift,List.map_flatMap,Function.comp_def])

def repeatSignal (i : Fin n) (v : Body rank n) (j : Port i) : Eqn rank (Fin (count n)) :=
  ⟨var (.h i j),v⟩

def groupCost (n : Nat) := Loop.budget n 2 + 6 + Loop.budget (stride n) 25 + 8

/-- Share the same ground signal across every port of this group. -/
def groupRun (i : Fin n) (tail : Page rank n) :
    DAG.Run ((LowerRun.indices (width i+1)).map
      (repeatSignal i (Pattern.lift (signal s i))) ++ tail) (groupCost n) :=
  let v := signalRun s i
  let row := Loop.mapOnto (repeatSignal i v.result)
    (d := 24) (fun j => ⟨repeatSignal i v.result j,24,rfl,Nat.le_refl _⟩) tail
  ⟨row.result,v.ticks+row.ticks+8,
    by rw [row.correct,v.correct],
    Nat.add_le_add_right (Nat.add_le_add v.bound
      (Nat.le_trans row.bound (Loop.mono (width_bound i) (Nat.le_refl _)))) _⟩

def groupedRun (n : Nat) : DAG.Run (lift (grouped s n)) (Loop.budget n (groupCost n)) :=
  let r := Loop.flatOnto (fun i : Fin n =>
    (LowerRun.indices (width i+1)).map (repeatSignal i (Pattern.lift (signal s i))))
    (groupRun s) []
  r.change (by
    simp [grouped,ports,lift,List.map_flatMap,Function.comp_def,number,Eqn.map,Pattern.sub]
    rfl)

end JCA.GroupRun
