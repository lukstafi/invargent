import JCA.PairRun.Fixed
import JCA.PairRun.Counts

namespace JCA.PairRun.Controls
open Fixed
open Words (System)

/-- Three source letters, two unary target symbols. Reverse the
    order of the two letters on the right in the negative control. -/
def ordered (same : Bool) : System (Fin 3) (Fin 0) :=
  [([.inl 0,.inl 2],if same then [.inl 0,.inl 2] else [.inl 2,.inl 0])]

theorem order_iff (same) :
    (numbered sig other 3 (ordered same)).result.Yes ↔ same = true := by
  rw [(words _).1]
  cases same with
  | true => exact ⟨fun _ => rfl,fun _ => ⟨Fin.elim0,by simp [Words.Satisfies,ordered]⟩⟩
  | false =>
    refine ⟨?_,fun h => by contradiction⟩
    rintro ⟨σ,h⟩
    have e := h _ (.head _)
    simp [ordered] at e

example : (numbered sig other 3 (ordered true)).result.Yes := (order_iff true).mpr rfl
example : ¬(numbered sig other 3 (ordered false)).result.Yes :=
  mt (order_iff false).mp (by decide)

def cycle (extra : Bool) : System (Fin 1) (Fin 1) :=
  [(if extra then [.inl 0,.inr 0] else [.inr 0],[.inr 0])]

theorem cycle_iff (extra) :
    (numbered sig other 1 (cycle extra)).result.Yes ↔ extra = false := by
  rw [(words _).1]
  cases extra with
  | false => exact ⟨fun _ => rfl,fun _ => ⟨fun _ => [],by simp [Words.Satisfies,cycle]⟩⟩
  | true =>
    refine ⟨?_,fun h => by contradiction⟩
    rintro ⟨σ,h⟩
    have e := congrArg List.length (h _ (.head _))
    simp [cycle] at e

def report {m d : Nat} (es : System (Fin d) (Fin m)) :=
  let r := numbered sig other d es
  (r.result.n,count r.result.n,r.result.equations,r.ticks)

def explicit {m d : Nat} (es : System (Fin d) (Fin m)) :=
  let r := numbered sig other d es
  let w := Flat.write mono r.result
  (r.result.n,count r.result.n,r.result.equations,r.ticks,r.ticks+w.ticks,w.result.size symbols)

def empty : System (Fin 0) (Fin 0) := []
def unit : System (Fin 0) (Fin 0) := [([],[])]

def inspect {n : Nat} (e : Eqn arity (Fin n)) : Nat × List Symbol :=
  let index := match e.lhs with
    | .hole i => i.val
    | .node .. => n
  (index,(Monadic.flatten mono e.rhs).word.map Subtype.val)

def markers := (numbered sig other 0 empty).result.sample.map inspect

open Symbol in
example : markers = [(6,[g,b,g,g,b,g,b,g]),(4,[g,b,g,b,g,b,g]),(2,[g,b,b,g,b,g])] := by decide

example : explicit empty = (1,8,9,667,1106,75) := by decide

/-- A repeated entry in the alphabet does not change solvability.
    The search charges for every name it passes on the way to the first hit. -/
def names : List (Fin 3) := [2,0,2,1]
theorem covered : ∀ a, a ∈ names := by decide

def searched (same : Bool) := Listed.run names id sig other (ordered same)

theorem searched_iff (same) : (searched same).result.Yes ↔ same = true :=
  (Listed.reduction names id sig other (fun h => h) covered distinct mono _).trans
    ((words (ordered same)).1.symm.trans (order_iff same))

end JCA.PairRun.Controls
