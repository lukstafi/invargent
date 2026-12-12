import JCA.GroupRun.Power

namespace JCA.GroupRun
open Groups
open Words (Gate Signature Letter step)

variable {S : Type} {rank : S → Nat} {m k : Nat} (s : Signature rank)

def input (k : Nat) (i : Fin m) : Body rank (m+k) := var (.z (Fin.castAdd k i))

def lowEq (j : Fin k) : Gate (Letter rank) (Fin m) → Eqn rank (Fin (count (m+k)))
  | .unit x => ⟨input k x,Pattern.lift s.base⟩
  | .letter a x u => ⟨step a (input k x),input k u⟩
  | .copy x u => ⟨input k x,input k u⟩
  | .product x _ _ => ⟨var (.z (Fin.natAdd m j)),input k x⟩

theorem lowEq_eq (j : Fin k) (g : Gate (Letter rank) (Fin m)) :
    lowEq s j g = number (lowGate s j g) := by
  cases g <;> simp [lowEq,number,lowGate,input,data,step,Eqn.map,Pattern.sub,var]

def principal (k : Nat) (i : Fin m) : Eqn rank (Fin (count (m+k))) :=
  ⟨var (.h (Fin.castAdd k i) 0),Pattern.lift s.tip⟩

variable (gs : Array (Gate (Letter rank) (Fin m)))

/-- An array lookup and one fixed equation per gate. The two indices
    are ready when the unary node of a letter gate is built. -/
def lowRun :
    DAG.Run (lift (low s (fun i : Fin gs.size => gs[i]))) (Loop.budget gs.size 41) :=
  let r := Loop.mapOnto (fun j : Fin gs.size => lowEq s j gs[j])
    (d := 40) (fun j => ⟨lowEq s j gs[j],40,rfl,Nat.le_refl _⟩) []
  r.change (by simp [lift,low,Function.comp_def,lowEq_eq])

private def pushLink (j : Fin k) (g : Gate (Letter rank) (Fin m)) (t : Page rank (m+k)) :
    Page rank (m+k) :=
  match g with
  | .product _ u q =>
    ⟨var (.h (Fin.natAdd m j) 0),var (.y (Fin.castAdd k u) 0)⟩ ::
    ⟨var (.y (Fin.natAdd m j) 0),var (.y (Fin.castAdd k q) 0)⟩ :: t
  | _ => t

private theorem pushLink_eq (j : Fin k) (g : Gate (Letter rank) (Fin m)) (t : Page rank (m+k)) :
    pushLink j g t = lift (link j g) ++ t := by
  cases g <;> rfl

/-- Only a product contributes links. Each step reads one gate and
    prepends zero or two equations between numbered holes. -/
def linksRun :
    DAG.Run ((LowerRun.indices gs.size).flatMap fun j => lift (link j gs[j]))
      (Loop.budget gs.size 96) :=
  let r := Loop.flatOnto (fun j : Fin gs.size => lift (link j gs[j]))
    (d := 96) (fun j t => ⟨pushLink j gs[j] t,96,pushLink_eq ..,Nat.le_refl _⟩) []
  r.change (List.append_nil _)

def sampleRun :
    DAG.Run (lift (sample s (fun i : Fin gs.size => gs[i])))
      (Loop.budget gs.size 96 + Loop.budget m 33) :=
  let t := linksRun gs
  let r := Loop.mapOnto (principal (m := m) s gs.size) (d := 32)
    (fun i => ⟨principal s gs.size i,32,rfl,Nat.le_refl _⟩) t.result
  ⟨r.result,t.ticks + r.ticks,
    by
      rw [r.correct,t.correct]
      simp [lift,sample,List.map_flatMap,Function.comp_def,number,Eqn.map,Pattern.sub]
      intro _ _; rfl,
    Nat.add_le_add t.bound r.bound⟩

end JCA.GroupRun
