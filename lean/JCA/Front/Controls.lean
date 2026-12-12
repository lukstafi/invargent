import JCA.Front.Compiler

namespace JCA.Front.Controls
open Monadic Words
def rank : Option Bool → Nat
  | none => 0
  | some _ => 1

theorem mono (s) : rank s ≤ 1 := by cases s <;> simp [rank]

def a : Letter rank := ⟨some false,rfl⟩
def b : Letter rank := ⟨some true,rfl⟩
def k : Pattern rank (Fin 0) := .node none Fin.elim0
def d (_ : Unit) : Constraint rank (Fin 0) := []
def c (x : Letter rank) (_ : Unit) : Constraint rank (Fin 0) := [⟨step a k,step x k⟩]
def alphabet : Alphabet rank := ⟨.node none Fin.elim0,none,some false,by decide⟩
def symbols : List (Option Bool) := [none,some false,some true]
theorem all (s) : s ∈ symbols := by cases s with
  | none => decide
  | some v => cases v <;> decide

def run (x) := execute (fun _ => False) mono symbols [()] d (c x) a b

def counts (x) :=
  let out := run x
  (out.1.1,out.1.2.length,Direct.cells out.1.2,out.2)

theorem boundary (x : Letter rank) : Solvable (run x).1.2 ↔ a = x := by
  rw [run,(plain_reduction mono symbols [()] d (c x) a b alphabet all
    (fun _ => by simp) (by decide)).2.2]
  constructor
  · rintro ⟨B,E,h⟩
    obtain ⟨⟨v,m,_⟩,imp⟩ := h ()
    have eq := imp v m (by simp [d,Holds]) _ (.head _)
    exact (next_inj eq).1
  · rintro rfl
    exact ⟨Empty,[],fun _ =>
      ⟨⟨Fin.elim0,⟨Empty.elim,by simp [Holds]⟩,by simp [Holds,d]⟩,by simp [c,Holds]⟩⟩

end JCA.Front.Controls

namespace JCA.Front.Controls

example : Words.Solvable (run a).1.2 := (boundary _).mpr rfl
example : ¬Words.Solvable (run b).1.2 := mt (boundary _).mp (by decide)

set_option maxRecDepth 4096 in
example : counts a = (24,13,87,1343) := by rfl

/-- Both rows ask for x = x. The second also assumes it, so the two
    final reachability queries refer to different stages. -/
private def self : Constraint rank (Fin 1) := [⟨.hole 0,.hole 0⟩]

private def rows (universal : Bool) :=
  prepareRun (fun _ => universal = true) mono symbols [false,true]
    (fun i => if i then self else []) (fun _ => self)

def rowCounts (universal : Bool) :=
  let t := rows universal
  (t.result.logic.length, t.result.links.length, t.result.words.map (·.1.length), t.ticks)

-- An existential word has a shared part before its local part.
set_option maxRecDepth 4096 in
example : rowCounts false = (384,4,[2,2,2],2031) := by rfl
set_option maxRecDepth 4096 in
example : rowCounts true = (385,4,[1,1,1],2037) := by rfl

/-- The unconditional clauses for the variable's diagonal record
    reflexivity at stage zero, then the goal in that row. -/
def diagonal := (rows true).result.logic.filterMap fun
  | [(.path i k (.inr _) (.inr _),true)] => some (i,k)
  | _ => none

set_option maxRecDepth 4096 in
example : diagonal = [(false,0),(false,2),(true,0),(true,3)] := by rfl

end JCA.Front.Controls
