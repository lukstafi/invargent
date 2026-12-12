import InvarGenT.Progress.Envelope
import InvarGenT.Progress.Job

namespace InvarGenT.Progress.Envelope
open Indexed

def seed := TypeExpr.data 8 (.lit (0 : Int))

def only (t b : Int) : Definition :=
  let c := rows t b (.var 7)
  ⟨1,⟨[],.arr seed .bool⟩,[],
    .abs c.arms c.m c.guards fun i => if i.val = 0 then .var 10 [] else .var 11 []⟩

/-- The two booleans and a packaged input are globals. The definition
    itself is checked once for all inputs. -/
def job (t b : Int) : Job where
  signature := [packet]
  globals := [(10,⟨[],.bool⟩),(11,⟨[],.bool⟩),(12,⟨[],seed⟩)]
  defs := [only t b]
  main := .app seed (.var 1 []) (.var 12 [])
  expected := .bool

theorem inferred : Indexed.result Linear.solve 0 [packet] = [8] := by decide

theorem typed (t b : Int) : (job t b).check Linear.solve 0 := by
  unfold Job.check
  rw [show (job t b).signature = [packet] from rfl,inferred]
  simp only [job,validate,Bool.and_eq_true]
  constructor
  · rfl
  · change Indexed.run Linear.solve 0
      ((job 0 0).main.gen [8] ((only 0 0).extend (job 0 0).globals) false [] .bool) = true
    decide

theorem accepts_iff (t b : Int) :
    Screen.accepts (job t b) Linear.solve 0 ↔ b ≤ max 1 t := by
  rw [Screen.accepts,typed,Screen.screen,show (job t b).signature = [packet] from rfl,inferred]
  have present : Screen.registers [packet] (job t b).defs (job t b).main = true := rfl
  rw [present]
  rw [← complete t b (.var 7)]
  simp only [job,Screen.checkAll,List.all_cons,List.all_nil,Bool.true_and,Bool.and_true]
  let c := rows t b (.var 7)
  let bodies : Fin 2 → Code := fun i => if i.val = 0 then .var 10 [] else .var 11 []
  have q : c.tagged [packet] [8] (fun i => (bodies i).erase) =
      c.tagged [packet] [] (fun _ => .lit 0) := by
    funext i
    change Fin 2 at i
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  change (c.check [packet] [8] (fun i => (bodies i).erase) && true && true) = true ↔ _
  simp only [Bool.and_true,Screen.Cases.check,q]
  rfl

end InvarGenT.Progress.Envelope
