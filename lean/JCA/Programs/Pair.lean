import JCA.Programs.Fold
import JCA.Programs.Linear

namespace JCA.Programs.Fixed
open Binary.Signature Branching Pattern

namespace Context
variable {X Y : Type}

def map (σ : X → Term Y) : Context X → Context Y
  | .here => .here
  | .left p t => .left (map σ p) (reify ((embed t).sub σ))
  | .right t p => .right (reify ((embed t).sub σ)) (map σ p)

theorem write_map (p : Context X) (σ : X → Term Y) (t : T) :
    (p.map σ).write t = (p.write t).sub σ := by
  induction p with
  | here => rw [map,write,write,sub_lift]
  | left p u ih | right u p ih =>
    rw [map,write,write,embed_reify,ih,fork,fork,sub]
    congr 1; funext j; split <;> rfl

end Context

/-- Exactly two implications and one equation per side. The input
    goes in one position in the first conclusion. -/
structure Pair (V : Type) where
  pre : Bool → JCA.Eqn arity V
  lhs : Term V
  rhs : Context V
  other : JCA.Eqn arity V

def Pair.post {V : Type} (p : Pair V) (t : T) : Bool → JCA.Eqn arity V
  | false => ⟨p.lhs,p.rhs.write t⟩
  | true => p.other

def Pair.accepts {V : Type} (p : Pair V) (t : T) :=
  HasAnswer (fun i => [p.pre i]) (fun i => [p.post t i])

namespace Pin
open Chains (System Data Goal)

variable {I C X : Type} [DecidableEq I] [DecidableEq C] (M : System I C X) (x : X)

abbrev target := (pin M x (.leaf M.base)).target none

def tail := merge ([Goal.colour,Goal.synchronize].map
  (row (target M x) (left M x (.leaf M.base)) false))

def pair : Pair (target M x).Var where
  pre i := (D (E M x) (left M x (.leaf M.base)) i).head (by simp [D,relabel,
    Binary.Problem.Index.D,Binary.Signature.translate,Binary.Problem.Index.reduce,
    Binary.Row.packed])
  lhs := (conclusion (E M x) (left M x (.leaf M.base)) false).lhs
  rhs := .left ((path M).map (fun y => hole (.inl (copy y)))) (reify (tail M x).rhs)
  other := conclusion (E M x) (left M x (.leaf M.base)) true

theorem pre (i : Bool) :
    [(pair M x).pre i] = D (E M x) (left M x (.leaf M.base)) i := rfl

theorem post (w : Data C) (i : Bool) :
    (pair M x).post (Binary.Signature.ground (word M w)) i =
      conclusion (E M x) (left M x w) i := by
  cases i with
  | true => rfl
  | false =>
    classical
    have e := at_blank M x w
    rw [Pair.post,pair,Context.write,Context.write_map,embed_reify,← e]
    rfl

theorem fixed (w : Data C) :
    (pair M x).accepts (Binary.Signature.ground (word M w)) ↔ ∃ d, M.Solves d ∧ d x = w := by
  simp only [Pair.accepts,pre,post]
  exact (folded _ _ _).trans (instance_iff M x w)

end Pin
end JCA.Programs.Fixed
