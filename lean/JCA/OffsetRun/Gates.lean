import JCA.OffsetRun.Grid

namespace JCA.OffsetRun
open Offsets GroupRun.Loop
open Words (Gate Signature step)
variable {S A : Type} {rank : S → Nat} {m k : Nat} (s : Signature rank)

def input (k : Nat) (i : Fin m) : Pattern rank (Fin (width (m+k))) := var (.z (Fin.castAdd k i))

def check (j : Fin k) : Gate A (Fin m) → Eqn rank (Fin (width (m+k)))
  | .unit x => ⟨input k x,Pattern.lift s.base⟩
  | .letter _ x u => ⟨step s.g (input k x),input k u⟩
  | .copy x u => ⟨input k x,input k u⟩
  | .product x _ _ => ⟨var (.z (Fin.natAdd m j)),input k x⟩

theorem check_eq (j : Fin k) (g : Gate A (Fin m)) :
    check s j g = number (test s j g) := by
  cases g <;> simp [check,input,test,data,step,number,Eqn.map,Pattern.sub,var]

def pin (k : Nat) (i : Fin m) : Eqn rank (Fin (width (m+k))) :=
  ⟨var (.h (Fin.castAdd k i)),Pattern.lift s.base⟩

def tie (j : Fin k) (g : Gate A (Fin m)) (t : Row rank (m+k)) : Row rank (m+k) :=
  match g with
  | .product _ u r =>
    ⟨var (.h (Fin.natAdd m j)),var (.y (Fin.castAdd k u))⟩ ::
    ⟨var (.y (Fin.natAdd m j)),var (.y (Fin.castAdd k r))⟩ :: t
  | _ => t

theorem tie_eq (j : Fin k) (g : Gate A (Fin m)) (t : Row rank (m+k)) :
    tie j g t = indexed (link rank j g) ++ t := by cases g <;> rfl

variable (gs : Array (Gate A (Fin m)))

/-- Each gate uses one array probe and a constant-size template with
    at most two coordinate placements, a step and one equation. -/
def checksRun :
    DAG.Run (indexed (checks s (fun j : Fin gs.size => gs[j]))) (budget gs.size 49) :=
  let r := mapOnto (fun j : Fin gs.size => check s j gs[j]) (d := 48)
    (fun j => ⟨check s j gs[j],48,rfl,Nat.le_refl _⟩) []
  r.change (by simp [indexed,checks,Function.comp_def,check_eq])

/-- Build the example from right to left. Products contribute two
    ties, each placing two coordinates. Every data slot has one pin. -/
def sampleRun :
    DAG.Run (indexed (sample s (fun j : Fin gs.size => gs[j])))
      (budget gs.size 80 + budget m 33) :=
  let t := flatOnto (fun j : Fin gs.size => indexed (link rank j gs[j])) (d := 80)
    (fun j tail => ⟨tie j gs[j] tail,80,tie_eq ..,Nat.le_refl _⟩) []
  let r := mapOnto (pin (m := m) s gs.size) (d := 32)
    (fun i => ⟨pin s gs.size i,32,rfl,Nat.le_refl _⟩) t.result
  ⟨r.result,t.ticks+r.ticks,
    by
      rw [r.correct,t.correct]
      simp [sample,indexed,List.map_flatMap,Function.comp_def,pin,number,Eqn.map,Pattern.sub,var],
    Nat.add_le_add t.bound r.bound⟩

end JCA.OffsetRun
