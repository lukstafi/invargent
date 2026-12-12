import JCA.GroupRun.Tags
import JCA.GroupRun.Ports
import JCA.GroupRun.Gates
import JCA.GroupRun.Packet

namespace JCA.GroupRun
open Groups
open Words (Gate Signature Letter)
variable {S : Type} {rank : S → Nat} {m : Nat} (s : Signature rank) (b : Letter rank)

def rowsCost (n : Nat) :=
  3*basicCost n + Loop.budget n (groupCost n) + Loop.budget n (tagCost n)

def renderCost (m k : Nat) :=
  rowsCost (m+k) + Loop.budget k 41 + Loop.budget k 96 + Loop.budget m 33 + 6

def table (gs : Array (Gate (Letter rank) (Fin m))) :=
  let atGate := fun j : Fin gs.size => gs[j]
  convert (Problem.mk (m+gs.size) (pre s b (sample s atGate)) (post s (low s atGate)))

/-- Emit each list onto its final tail. No gate lookup traverses a list
    and no concatenation copies an already completed row. -/
def render (gs : Array (Gate (Letter rank) (Fin m))) :
    DAG.Run (table s b gs) (renderCost m gs.size) :=
  let n := m+gs.size
  let lo := lowRun s gs
  let hi := sampleRun s gs
  let p := basicRun s n .pins lo.result
  let t := tagsRun s b n hi.result
  let a := basicRun s n .meet []
  let g := groupedRun s n
  let u := basicRun s n .agree []
  ⟨⟨n,a.result,p.result,g.result,u.result,t.result⟩,
    lo.ticks + hi.ticks + p.ticks + t.ticks + a.ticks + g.ticks + u.ticks + 6,
    by
      rw [a.correct,p.correct,g.correct,u.correct,t.correct,hi.correct,lo.correct,
        List.append_nil,List.append_nil]
      simp only [table,convert,pre,post,lift_append]
      rfl,
    by
      have := lo.bound
      have := hi.bound
      have := a.bound
      have := p.bound
      have := t.bound
      have := g.bound
      have := u.bound
      change _ ≤ rowsCost n + Loop.budget gs.size 41 + Loop.budget gs.size 96 +
        Loop.budget m 33 + 6
      unfold rowsCost
      omega⟩

def buildCost (m k : Nat) := 5*k + 2 + renderCost m k

def buildRun (ls : List (Gate (Letter rank) (Fin m))) :
    DAG.Run (convert (Groups.build s b ls)) (buildCost m ls.length) :=
  let gs := LowerRun.Meter.array ls
  let out := render s b gs.result
  ⟨out.result,gs.ticks+out.ticks,by rw [out.correct,gs.correct]; rfl,
    Nat.add_le_add gs.bound (Nat.le_trans out.bound
      (by rw [gs.correct,List.size_toArray]; exact Nat.le_refl _))⟩

theorem rows_cost (n : Nat) :
    rowsCost n = n * (200*stride n + 12*n + 85) + 5 := by
  rw [rowsCost,basicCost,Loop.budget,Nat.mul_add 3,Nat.mul_left_comm 3 n]
  have combine (a b c : Nat) :
      n*a+3+(n*b+1)+(n*c+1) = n*(a+b+c)+5 := by
    rw [Nat.mul_add,Nat.mul_add]
    omega
  simp only [Loop.budget,Nat.mul_one]
  rw [combine]
  congr 2
  unfold groupCost tagCost Loop.budget
  omega

end JCA.GroupRun
