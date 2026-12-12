import JCA.PairRun.Power

namespace JCA.PairRun
open PairWords
open Words (Signature Letter)
open Groups (width Port ports)
open GroupRun (stride width_bound)
variable {S : Type} {rank : S → Nat} {n : Nat} (s : Signature rank) (b : Letter rank)

def align (rank : S → Nat) (i : Fin n) (j : Port i) : Eqn rank (Fin (count n)) :=
  ⟨var (.y i j),var (.z i)⟩

def meetCost (n : Nat) := GroupRun.Loop.budget n (GroupRun.Loop.budget (stride n) 41 + 8)

def meetRun (rank : S → Nat) (n : Nat) :
    DAG.Run (indexed (meet rank n)) (meetCost n) :=
  let r := GroupRun.Loop.flatOnto
    (fun i : Fin n => (LowerRun.indices (width i+1)).map (align rank i))
    (d := GroupRun.Loop.budget (stride n) 41 + 8)
    (fun i t =>
      let g := GroupRun.Loop.mapOnto (align rank i) (d := 40)
        (fun j => ⟨align rank i j,40,rfl,Nat.le_refl _⟩) t
      (LowerRun.Meter.step g id 8).weaken (Nat.add_le_add_right
        (GroupRun.Loop.mono (width_bound i) (Nat.le_refl _)) _)) []
  r.change (by simp [indexed,meet,ports,List.map_flatMap,Function.comp_def,align,number,Eqn.map]; rfl)

def pin (i : Fin n) (v : Term rank n) (j : Port i) : Eqn rank (Fin (count n)) :=
  ⟨var (.h i j),v⟩

def pinCost (n : Nat) := 6*n + 28 + GroupRun.Loop.budget (stride n) 25

/-- Every port in this group points to the same low marker term. -/
def pinRun (i : Fin n) (tail : Page rank n) :
    DAG.Run ((LowerRun.indices (width i+1)).map (pin i (Pattern.lift (low s b i))) ++ tail)
      (pinCost n) :=
  let v := lowRun (X := Fin (count n)) s b i
  let r := GroupRun.Loop.mapOnto (pin i v.result) (d := 24)
    (fun j => ⟨pin i v.result j,24,rfl,Nat.le_refl _⟩) tail
  ⟨r.result,v.ticks+8+r.ticks,
    by rw [r.correct,v.correct],
    Nat.add_le_add (by have := v.bound; omega)
      (Nat.le_trans r.bound (GroupRun.Loop.mono (width_bound i) (Nat.le_refl _)))⟩

def pinsRun (n : Nat) :
    DAG.Run (indexed (pins s b n)) (GroupRun.Loop.budget n (pinCost n)) :=
  let r := GroupRun.Loop.flatOnto
    (fun i : Fin n => (LowerRun.indices (width i+1)).map (pin i (Pattern.lift (low s b i))))
    (pinRun s b) []
  r.change (by
    simp [indexed,pins,ports,List.map_flatMap,Function.comp_def,pin,number,Eqn.map,Pattern.sub]
    rfl)

end JCA.PairRun
