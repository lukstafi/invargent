import JCA.Chains.Output
import JCA.Branching.Chains

namespace JCA.Branching
open Binary.Signature

variable {S V : Type} {r : S → Nat} {m : Nat}

/-- An explicit pointer for every child, including the padding children. -/
inductive Gate (r : S → Nat) (V : Type) (m : Nat) where
  | hole (v : V)
  | node (s : S) (children : Fin (r s) → Fin m)

def Gate.uses (j : Fin m) : Gate r V m → Prop
  | .hole _ => False
  | .node _ children => ∃ i, children i = j

def Gate.eval (f : Fin m → Pattern r V) : Gate r V m → Pattern r V
  | .hole v => .hole v
  | .node s children => .node s fun i => f (children i)

structure Circuit (r : S → Nat) (V : Type) (m : Nat) where
  gate : Fin m → Gate r V m
  outputs : List (Fin m)
  acyclic : ∃ rank : Fin m → Nat, ∀ i j, (gate i).uses j → rank j < rank i

def sides (D C : Bool → Constraint r V) : List (Pattern r V) :=
  [false,true].flatMap fun b => (D b ++ C b).flatMap fun e => [e.lhs,e.rhs]

def Circuit.Displays (c : Circuit r V m) (D C : Bool → Constraint r V) :=
  ∃ f : Fin m → Pattern r V, (∀ i, (c.gate i).eval f = f i) ∧ c.outputs.map f = sides D C

namespace Padding
variable (P : Padding r)

def constant : Gate r V m := .node P.a fun i => (P.zeroElim i).elim

theorem constant_eval (g : Fin m → Pattern r V) : P.constant.eval g = P.null := by
  rw [constant,Gate.eval,Padding.null]
  congr 1; funext i; exact (P.zeroElim i).elim

def toGate : Binary.Graph.Gate V m → Gate r V (m+1)
  | .atom => P.constant
  | .hole v => .hole v
  | .fork x y => .node P.f fun i =>
    if i.val = 0 then x.succ else if i.val = 1 then y.succ else 0

def depths (d : Fin m → Nat) : Fin (m+1) → Nat := Fin.cases 0 (fun i => d i + 1)

theorem old_gate {g : Binary.Graph.Gate V m} (d : Fin m → Nat) {i : Fin m}
    (smaller : ∀ j, g.uses j → d j < d i) (j : Fin (m+1))
    (use : (P.toGate g).uses j) : depths d j < depths d i.succ := by
  cases g with
  | hole => exact use.elim
  | atom =>
    obtain ⟨z,_⟩ := use
    exact (P.zeroElim z).elim
  | fork x y =>
    obtain ⟨z,rfl⟩ := use
    have l := smaller x (.inl rfl)
    have b := smaller y (.inr rfl)
    dsimp only
    split
    · exact Nat.succ_lt_succ l
    · split
      · exact Nat.succ_lt_succ b
      · exact Nat.zero_lt_succ _

/-- Allocate gate zero once for the shared padding constant. -/
def circuit (c : Binary.Graph.Circuit V m) : Circuit r V (m+1) where
  gate := Fin.cases P.constant (fun i => P.toGate (c.gate i))
  outputs := c.outputs.map Fin.succ
  acyclic := by
    obtain ⟨d,lt⟩ := c.acyclic
    refine ⟨depths d,?_⟩
    intro i j use
    cases i using Fin.cases with
    | zero =>
      obtain ⟨z,_⟩ := use
      exact (P.zeroElim z).elim
    | succ i => exact P.old_gate d (lt i) j use

def values (f : Fin m → Term V) : Fin (m+1) → Pattern r V :=
  Fin.cases P.null (fun i => P.pad.term (f i))

theorem gate_eval (f : Fin m → Term V) (g : Binary.Graph.Gate V m) :
    (P.toGate g).eval (P.values f) = P.pad.term (Chains.Output.ranked f g) := by
  cases g with
  | hole => rfl
  | atom =>
    rw [Chains.Output.ranked,Frames.term]
    rw [toGate,constant_eval]
    exact (P.sub_null _).symm
  | fork x y =>
    rw [Chains.Output.ranked,Frames.term]
    change Gate.eval _ (Gate.node P.f _) = Pattern.sub _ (P.pair _ _)
    rw [P.sub_pair,Padding.pair,Gate.eval]
    congr 1; funext i
    split
    · rfl
    · split <;> rfl

theorem outputs (c : Binary.Graph.Circuit V m) (D C : Bool → Constraint arity V)
    (ok : Chains.Output.Displays c D C) :
    (P.circuit c).Displays (P.rows D) (P.rows C) := by
  obtain ⟨f,eval,out⟩ := ok
  refine ⟨P.values f,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact P.constant_eval (P.values f)
    | succ i =>
      change (P.toGate (c.gate i)).eval (P.values f) = P.pad.term (f i)
      rw [gate_eval,eval]
  · have mapped : sides (P.rows D) (P.rows C) = (Chains.Output.sides D C).map P.pad.term := by
      simp [sides,Chains.Output.sides,rows,Frames.translate,Frames.eqn,List.map_flatMap,
        List.flatMap_map,Function.comp_def]
    rw [mapped,← out]
    simp only [circuit,List.map_map]
    rfl

variable {I C X : Type} [DecidableEq I] [DecidableEq C] {M : Chains.System I C X} {n : Nat}

/-- A circuit for all eight terms of the final padded instance. -/
theorem output (B : M.Input n) :
    ∃ m ≤ Binary.Problem.Index.graphBound (Chains.System.chainBound (n+1)) + 1,
      ∃ c : Circuit r (M.augment.target none).Var m,
        c.outputs.length = 8 ∧ c.Displays (P.rows M.compile.D) (P.rows M.compile.C) := by
  obtain ⟨m,bound,c,len,ok⟩ := B.output
  exact ⟨m+1,Nat.succ_le_succ bound,P.circuit c,(List.length_map _).trans len,P.outputs c _ _ ok⟩

end Padding
end JCA.Branching
