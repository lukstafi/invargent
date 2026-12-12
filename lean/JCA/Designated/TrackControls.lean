import JCA.Designated.FiniteTracks

namespace JCA.Designated.Tracks.Example
open Pattern

def rank (_ : Bool) := 0

def atom (b : Bool) : Tree rank := .node b Fin.elim0
def term (b : Bool) : Pattern rank Empty := .node b Fin.elim0

theorem term_eval (b : Bool) (d : Empty → Tree rank) : (term b).eval d = atom b := by
  rw [term,eval,atom]
  exact congrArg _ (funext fun i => Fin.elim0 i)

def rules := [(atom false,atom true)]

theorem letters (s : Bool) : s ∈ [false,true] := by cases s <;> simp

theorem cant_reverse {x y : Tree rank} (h : Path (system rules) x y)
    (start : x = atom true) : y = atom true := by
  induction h with
  | rule e =>
    have eq := List.mem_singleton.mp e
    have a := (Prod.mk.inj eq).1
    exact (Bool.noConfusion (Tree.node.inj (start.symm.trans a)).1)
  | same => exact start
  | trans _ _ a b => exact b (a start)
  | inside i => exact Fin.elim0 i

/-- A one-way ground rule can be followed in the paired comparisons.
    Reversing the query is impossible despite every comparison being
    symmetric and both bodies being free to use every port. -/
theorem directed_control :
    TwoCalls (atom false) (system rules) (term false) (term true) ∧
    ¬ TwoCalls (atom false) (system rules) (term true) (term false) := by
  have ok := fun u v => two_calls (atom false) u v rules _ ([] : List Empty) letters
    (fun x => nomatch x)
  constructor
  · refine (ok _ _).mpr ⟨Empty.elim,?_⟩
    rw [term_eval,term_eval]
    exact .rule (List.mem_singleton.mpr rfl)
  · intro h
    obtain ⟨d,run⟩ := (ok _ _).mp h
    rw [term_eval,term_eval] at run
    exact Bool.noConfusion (Tree.node.inj (cant_reverse run rfl)).1

end JCA.Designated.Tracks.Example
