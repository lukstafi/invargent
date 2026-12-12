import JCA.PairWords.Reduction
import JCA.LowerRun.Controls

namespace JCA.PairWords.Controls
open Words
open LowerRun.Controls (rank sig mono input)

def code (x : Letter rank) := if x.val = some true then 1 else 0

theorem inj {x y : Letter rank} (eq : code x = code y) : x = y := by
  obtain ⟨_|a,hx⟩ := x
  · contradiction
  obtain ⟨_|d,hy⟩ := y
  · contradiction
  cases a <;> cases d <;> simp [code] at eq ⊢

def swap (same : Bool) := compile sig LowerRun.Controls.right code (input same)

theorem verdict (same) : (swap same).Yes ↔ same = true :=
  (reduction sig LowerRun.Controls.right code (by decide) inj mono _).trans
    (LowerRun.Controls.source same)

example : (swap true).Yes := (verdict true).mpr rfl
example : ¬ (swap false).Yes := mt (verdict false).mp (by decide)

/-- A single unit gate exercises all four roles, including the
    empty right word. -/
def one := problem sig LowerRun.Controls.right code
  ([.unit 0] : List (Gate (Letter rank) (Fin 1)))

def stats :=
  (one.n,(wires one.n).length,(one.d false).length,(one.c false).length,
    (one.d true).length,(one.c true).length)

theorem one_yes : one.Yes :=
  (gates sig LowerRun.Controls.right code (by decide) inj mono _).mpr
    ⟨fun _ => [],by simp [Gate.All,Gate.Holds]⟩

end JCA.PairWords.Controls
