import JCA.DAG.Unfold
import JCA.Certificate.Small

namespace JCA.DAG
open Certificate

variable {S : Type} {rank : S → Nat} {n m k : Nat}

/-- Actual finite data at the checker boundary. An arity-indexed vector
    stores every child pointer. All addresses are bounded by the table size. -/
inductive Cell (rank : S → Nat) (n k : Nat) where
  | input (x : Fin n)
  | node (f : S) (args : Vector (Fin k) (rank f))

abbrev Table (rank : S → Nat) (n k : Nat) := Vector (Cell rank n k) k

def Cell.gate : Cell rank n k → Gate rank (Fin n) (Fin k)
  | .input x => .input x
  | .node f a => .node f a.get

def graph (t : Table rank n k) : Graph rank (Fin n) (Fin k) :=
  ⟨Space.fin k,fun i => (t.get i).gate⟩

theorem get_ofFn {α : Type} (f : Fin k → α) (i : Fin k) : (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

def cellOf : Gate rank (Fin n) (Fin k) → Cell rank n k
  | .input x => .input x
  | .node f a => .node f (Vector.ofFn a)

@[simp] theorem gate_of (g : Gate rank (Fin n) (Fin k)) : (cellOf g).gate = g := by
  cases g with
  | input => rfl
  | node f a =>
    rw [cellOf,Cell.gate]
    exact congrArg (Gate.node f) (funext (get_ofFn a))

def tableOf (f : Fin k → Gate rank (Fin n) (Fin k)) : Table rank n k :=
  Vector.ofFn (fun i => cellOf (f i))

@[simp] theorem read_tableOf (f : Fin k → Gate rank (Fin n) (Fin k)) (i : Fin k) :
    (graph (tableOf f)).read i = f i := by simp [graph,tableOf,get_ofFn]

abbrev Mask (n : Nat) := Vector Bool n

def universal (u : Mask n) (i : Fin n) := u.get i = true

structure Plan (rank : S → Nat) (n k : Nat) where
  nodes : Table rank n k
  roots : Vector (Fin k) n

structure Problem (rank : S → Nat) (n m : Nat) where
  nodes : Table rank n m
  assumptions : Edges (Fin m)
  goals : Edges (Fin m)

def readEdges {I : Type} (t : I → Term rank n) (ps : Edges I) : Constraint rank (Fin n) :=
  ps.map fun p => ⟨t p.1,t p.2⟩

def Problem.Represents (P : Problem rank n m) (D C : Constraint rank (Fin n)) :=
  ∃ t, (graph P.nodes).Denotes t ∧ readEdges t P.assumptions = D ∧ readEdges t P.goals = C

def Plan.Realizes (B : Plan rank n k) (b : Bodies rank n) :=
  ∃ t, (graph B.nodes).Denotes t ∧ ∀ i, t (B.roots.get i) = b i

namespace Plan
variable (B : Plan rank n k) (u : Mask n)

def atRoot (j : Fin n) : Bool :=
  let root := B.roots.get j
  if u.get j then
    match (graph B.nodes).read root with
    | .input i => decide (i = j)
    | .node .. => false
  else
    decide (root ∈ (graph B.nodes).permitted (fun i => u.get i && decide (i < j)))

theorem atRoot_iff {b : Bodies rank n} (h : B.Realizes b) (base : Tree rank) (j : Fin n) :
    B.atRoot u j ↔
    (universal u j → b j = .hole j) ∧
      (¬universal u j → ∀ i, (b j).occurs i → universal u i ∧ i < j) := by
  obtain ⟨t,ok,e⟩ := h
  rw [← e j]
  by_cases hj : u.get j
  · simp only [atRoot,hj,if_true,universal,true_implies,not_true,false_implies,and_true]
    rw [ok (B.roots.get j)]
    cases (graph B.nodes).read (B.roots.get j) <;> simp [Gate.term]
  · simp only [atRoot,if_neg hj,decide_eq_true_eq,Graph.permitted_iff _ ok base]
    simp [Graph.Only,universal,hj]

def scope : Bool := (Space.fin n).list.all (B.atRoot u)

theorem scope_iff {b : Bodies rank n} (h : B.Realizes b) (base : Tree rank) :
    B.scope u ↔ Strategy (universal u) b := by
  rw [scope,Space.all]
  simp only [B.atRoot_iff u h base,forall_and,Strategy]

end Plan
end JCA.DAG
