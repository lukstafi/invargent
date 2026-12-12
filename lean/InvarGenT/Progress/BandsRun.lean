import InvarGenT.Progress.BandsJob
import InvarGenT.Progress.Two

namespace InvarGenT.Progress.Envelope
open Indexed Runtime

def dict (t b : Int) : Table where
  tag _ := 0
  code _ := 0
  blockAt _ := some packet.ctor
  fnAt _ := some (only t b).body.erase

def engine (t b : Int) := (dict t b).machine noCalls

def input (n : Int) : Store Address :=
  (((blank.push 10 (Address.boolean true)).push 11 (Address.boolean false)).push 12
    ((engine 0 0).block packet.ctor fun _ => Address.integer n))

def run (t b n : Int) :=
  (engine t b).run 4 (input n) (job t b).program

def answer (t b n : Int) :=
  run t b n >>= fun v => Outcome.value (v [])

/-- First matching row decides the boolean in the overlap. -/
theorem behavior (t b n : Int) :
    run t b n = if t ≤ n then .value (Address.boolean true)
      else if n+b ≤ t then .value (Address.boolean false) else .unmatched := by
  let env := (input n).push 1 ((engine t b).recursive (input n) 1 (only t b).body.erase)
  let saved := Address.child (env 1)
  let l : Option Unit := if t ≤ n then none else some ()
  let r : Option Unit := if n+b ≤ t then none else some ()
  have residual : run t b n = pairChoices (.value (saved 10)) (.value (saved 11)) l r := rfl
  have yes : saved 10 = Address.boolean true := by funext path; cases path <;> rfl
  have no : saved 11 = Address.boolean false := by funext path; cases path <;> rfl
  rw [residual,yes,no]
  unfold l r
  split <;> first | rfl | split <;> rfl

theorem exact (t b : Int) :
    Screen.accepts (job t b) Linear.solve 0 ↔
      ∀ n, n ≤ 0 → ∃ y, answer t b n = .value (.boolean y) := by
  rw [accepts_iff]
  constructor
  · intro safe n admissible
    rw [answer,behavior]
    split
    · exact ⟨true,rfl⟩
    · rw [if_pos (show n+b ≤ t by omega)]
      exact ⟨false,rfl⟩
  · intro all
    obtain ⟨y,eq⟩ := all (min 0 (t-1)) (by omega)
    rw [answer,behavior,if_neg (show ¬ t ≤ min 0 (t-1) by omega)] at eq
    split at eq
    · omega
    · contradiction

theorem gap (t b : Int) (hole : max 1 t < b) :
    run t b (min 0 (t-1)) = .unmatched := by
  rw [behavior,if_neg (by omega),if_neg (by omega)]

theorem replay :
    answer (-2) 1 (-3) = .value (.boolean false) ∧
    answer (-2) 2 (-3) = .unmatched ∧
    answer (-2) 0 (-2) = .value (.boolean true) := by decide

end InvarGenT.Progress.Envelope
