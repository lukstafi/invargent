import JCA.DAG.Verifier
import JCA.DAG.Tables

namespace JCA.DAG
open Certificate
variable {S : Type} {rank : S → Nat} {n m k : Nat}

abbrev Address (m k : Nat) := Fin m ⊕ Fin k

/-- The left table is the input. At a variable gate, take the
    corresponding strategy root and reuse its child pointers directly. -/
def plug (B : Plan rank n k) :
    Gate rank (Fin n) (Fin m) → Gate rank (Fin n) (Address m k)
  | .input x => ((graph B.nodes).read (B.roots.get x)).map Sum.inr
  | .node f a => .node f (fun j => Sum.inl (a j))

def join (P : Problem rank n m) (B : Plan rank n k) :
    Graph rank (Fin n) (Address m k) where
  space := (Space.fin m).union (Space.fin k)
  read
    | .inl i => plug B ((graph P.nodes).read i)
    | .inr i => ((graph B.nodes).read i).map Sum.inr

def left (k : Nat) (D : Edges (Fin m)) : Edges (Address m k) :=
  D.map fun e => (.inl e.1,.inl e.2)

def applied (t : Fin m → Term rank n) (s : Fin k → Term rank n) (b : Bodies rank n) :
    Address m k → Term rank n
  | .inl i => (t i).sub b
  | .inr i => s i

theorem right_term (t : Fin m → Term rank n) (s : Fin k → Term rank n)
    (b : Bodies rank n) (g : Gate rank (Fin n) (Fin k)) :
    (g.map Sum.inr).term (applied t s b) = g.term s := by cases g <;> rfl

variable {P : Problem rank n m} {B : Plan rank n k} {b : Bodies rank n}
    {t : Fin m → Term rank n} {s : Fin k → Term rank n}

theorem joined (tp : (graph P.nodes).Denotes t) (sb : (graph B.nodes).Denotes s)
    (roots : ∀ i, s (B.roots.get i) = b i) : (join P B).Denotes (applied t s b) := by
  rintro (i|j)
  · change (t i).sub b = (plug B ((graph P.nodes).read i)).term _
    rw [tp i]
    cases (graph P.nodes).read i with
    | input x =>
      rw [plug,right_term,← sb,roots]
      rfl
    | node => rfl
  · exact (sb j).trans (right_term t s b _).symm

theorem read_left (t : Fin m → Term rank n) (s : Fin k → Term rank n) (b : Bodies rank n)
    (D : Edges (Fin m)) :
    readEdges (applied t s b) (left k D) = (readEdges t D).map (Eqn.map b) := by
  simp [readEdges,left,applied,Eqn.map,Function.comp_def]

private theorem child_map {J K X : Type} {g : Gate rank X J} {i : J} {f : J → K}
    (m : i ∈ g.children) : f i ∈ (g.map f).children := by
  cases g with
  | input => contradiction
  | node =>
    obtain ⟨j,rfl⟩ := Gate.children_node.mp m
    exact Gate.children_node.mpr ⟨j,rfl⟩

theorem ordered {D : Edges (Address m k)} (sat : (join P B).Consistent D) :
    (graph P.nodes).Ordered ∧ (graph B.nodes).Ordered := by
  obtain ⟨η,v,h⟩ := sat
  constructor
  · apply Subrelation.wf _ (measure fun i => (v (.inl i)).nodes).wf
    intro i j edge
    have sub : (Sum.inl i : Address m k) ∈ ((join P B).read (.inl j)).children := by
      change i ∈ ((graph P.nodes).read j).children at edge
      change _ ∈ (plug B ((graph P.nodes).read j)).children
      cases e : (graph P.nodes).read j with
      | input => rw [e] at edge; contradiction
      | node =>
        rw [e] at edge
        exact child_map (f := Sum.inl) edge
    exact h.gates.decreases sub
  · apply Subrelation.wf _ (measure fun i => (v (.inr i)).nodes).wf
    intro i j edge
    exact h.gates.decreases (i := .inr j) (j := .inr i)
      (child_map (g := (graph B.nodes).read j) (f := Sum.inr) edge)

end JCA.DAG
