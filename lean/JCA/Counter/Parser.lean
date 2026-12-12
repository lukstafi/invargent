import JCA.Counter.Syntax
import JCA.TreeTest.Base

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S))

/-- On an instruction the automaton looks for three counter columns
    in order. An end marker is the empty trace. A complete input
    pairs the trace with an unmarked tree. -/
inductive Kind where
  | tick | raw | count (m : Move)
  | first (i : Fin M.length) | second (i : Fin M.length) | third (i : Fin M.length)
  | step | trace | accept | bad
  deriving DecidableEq

def leaf : Token M → Kind M
  | .zero => .tick
  | .state _ | .nil => .raw
  | .move m => .count m
  | .instruction i => .first i
  | .done => .trace

def combine : Kind M → Kind M → Kind M
  | .tick, .tick | .tick, .raw | .raw, .tick | .raw, .raw => .raw
  | .tick, .count m => if m = .zero then .bad else .count m
  | .first i, .count m => if (M.get i).a = m then .second i else .bad
  | .second i, .count m => if (M.get i).b = m then .third i else .bad
  | .third i, .count m => if (M.get i).c = m then .step else .bad
  | .step, .trace => .trace
  | .trace, .raw => .accept
  | _, _ => .bad

def moves : List Move := [.stay,.inc,.dec,.zero]

def all : List (Fin M.length) := List.ofFn id

theorem mem_all (i : Fin M.length) : i ∈ all M := List.mem_ofFn.mpr ⟨i,rfl⟩

def kinds : Binary.Cover (Kind M) where
  items := [.tick,.raw,.step,.trace,.accept,.bad] ++ moves.map .count ++
    (all M).map .first ++ (all M).map .second ++ (all M).map .third
  complete := by
    intro k
    cases k with
    | count m => cases m <;> simp [moves]
    | _ => simp [mem_all]

def tokens (ss : Binary.Cover S) : Binary.Cover (Token M) where
  items := [.zero,.nil,.done] ++ ss.items.map .state ++ moves.map .move ++
    (all M).map .instruction
  complete := by
    intro k
    cases k with
    | move m => cases m <;> simp [moves]
    | _ => simp [ss.complete,mem_all]

def parser (ss : Binary.Cover S) : TreeTest.Machine (Token M) (Kind M) :=
  ⟨tokens M ss,kinds M,leaf M,combine M⟩

def scan : Log M → Kind M
  | .leaf t => leaf M t
  | .fork l r => combine M (scan l) (scan r)

theorem parse (ss : Binary.Cover S) (t : Log M) : (parser M ss).eval t = scan M t := by
  induction t <;> simp_all [TreeTest.Machine.eval,scan] <;> rfl

end JCA.Counter
