import JCA.Chains.Bound

/- View the output circuit in the ranked signature of HasAnswer. -/
namespace JCA.Chains.Output
open Binary (Bin Row)
open Binary.Signature (embed translate)
open Binary.Graph (Gate Circuit)

variable {V : Type} {m : Nat}

def ranked (f : Fin m → Binary.Signature.Term V) : Gate V m → Binary.Signature.Term V
  | .atom => .node false (fun i => nomatch i)
  | .hole v => .hole v
  | .fork l r => .node true (fun i => if i.val = 0 then f l else f r)

theorem ranked_eval (g : Gate V m) (f : Fin m → Bin V) :
    ranked (fun i => embed (f i)) g = embed (g.eval f) := by
  cases g <;> rfl

def sides (D C : Bool → Constraint Binary.Signature.arity V) : List (Binary.Signature.Term V) :=
  [false,true].flatMap fun b => (D b ++ C b).flatMap fun e => [e.lhs,e.rhs]

def Displays (c : Circuit V m) (D C : Bool → Constraint Binary.Signature.arity V) :=
  ∃ f : Fin m → Binary.Signature.Term V, (∀ i, ranked f (c.gate i) = f i) ∧ c.outputs.map f = sides D C

theorem translate_roots (rows : Bool → Row V) :
    (Binary.roots rows).map embed =
      sides (fun b => translate (rows b).premise) (fun b => translate (rows b).conclusion) := by
  simp [Binary.roots,sides,translate,List.map_flatMap,List.flatMap_map,Function.comp_def]

theorem displays {c : Circuit V m} {rows : Bool → Row V}
    (h : c.Renders (Binary.roots rows)) :
    Displays c (fun b => translate (rows b).premise) (fun b => translate (rows b).conclusion) := by
  obtain ⟨f,eval,out⟩ := h
  refine ⟨fun i => embed (f i),fun i => by rw [ranked_eval,eval],?_⟩
  rw [← translate_roots,← out,List.map_map]
  rfl

end JCA.Chains.Output

namespace JCA.Chains.System.Input
variable {I C X : Type} [DecidableEq I] [DecidableEq C] {R : System I C X} {n : Nat}

/-- The circuit emits exactly the eight ranked terms used by
    System.reduction, in row order and premise before conclusion. -/
theorem output (B : R.Input n) :
    ∃ m ≤ Binary.Problem.Index.graphBound (chainBound (n+1)),
      ∃ c : Binary.Graph.Circuit (R.augment.target none).Var m,
        c.outputs.length = 8 ∧ Output.Displays c R.compile.D R.compile.C := by
  obtain ⟨m,bound,c,len,h⟩ := B.circuit
  exact ⟨m,bound,c,len,Output.displays h⟩

end JCA.Chains.System.Input
