import JCA.Direct.Replay
import JCA.Monadic.Controls

namespace JCA.Direct.Example
open Monadic.Controls Words.Controls

def literal (p : Nat × Bool) : String :=
  (if p.2 then "" else "-") ++ toString (p.1+1)

def dimacs (cs : Words.ThreeSAT.Formula Nat) : String :=
  let header := s!"p cnf {3*cs.length} {cs.length}\n"
  cs.foldl (fun s c => s ++ s!"{literal c.1} {literal c.2.1} {literal c.2.2} 0\n") header

def emit (positive : Bool) : IO Unit :=
  IO.print (dimacs (Fast.sat prefixU mono [false,true] [false,true] D (if positive then C else bad)))

attribute [local instance] Decision.termEq

def matchesExpected (bs : List Bool) : Bool :=
  match Fast.check prefixU mono [false,true] [false,true] D C bs with
  | some [⟨x,p⟩,⟨y,q⟩] =>
    decide (x = .hole (.inl 0) ∧ p = .hole (.inl 0) ∧ y = .hole (.inl 1) ∧
      q = .node true fun _ => .hole (.inl 0))
  | _ => false

theorem correct {bs} (h : matchesExpected bs) :
    Fast.check prefixU mono [false,true] [false,true] D C bs = some expected := by
  unfold matchesExpected at h
  split at h
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true h
    assumption
  · contradiction

def test (file : System.FilePath) : IO Unit := do
  let tape := (← IO.FS.readFile file).toList
  unless tape.all (fun b => b == '0' || b == '1') do throw (IO.userError "non-bit")
  let bs := tape.map (· == '1')
  unless matchesExpected bs do throw (IO.userError "answer differs")
  let cs := Fast.sat prefixU mono [false,true] [false,true] D C
  if Fast.verify cs bs.tail || Fast.verify cs (List.replicate bs.length false) then
    throw (IO.userError "negative control passed")
  IO.println "recovered h = h, y = g(h) and rejected the short and all-zero tapes"

end JCA.Direct.Example
