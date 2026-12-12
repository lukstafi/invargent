import JCA.SampleDAG.Tuple

namespace JCA.SampleDAG
open LinearExamples Certificate
open DAG (Graph Gate Address Problem Edges readEdges)

variable {S X Y I J : Type} {rank : S → Nat} {n m k w : Nat}

/-- A model of a larger graph rules out cycles on any included table
    whose constructor edges survive the inclusion. -/
theorem ordered_of_model {G : Graph rank X I} {D : Edges I}
    (sat : G.Consistent D) {H : Graph rank Y J} (addr : J → I)
    (edge : ∀ {i j}, i ∈ (H.read j).children → addr i ∈ (G.read (addr j)).children) :
    H.Ordered := by
  obtain ⟨η,v,h⟩ := sat
  apply Subrelation.wf _ (measure fun i => (v (addr i)).nodes).wf
  intro i j sub
  exact h.gates.decreases (edge sub)

/-- Substitute a tuple root at each coordinate in the question.
    The addresses of its children stay in the tuple's own table. -/
def substitute (B : Scheme rank n m k) :
    Gate rank (Fin n) (Fin w) → Gate rank (Fin m) (Address w k)
  | .input x => ((DAG.graph B.nodes).read (B.roots.get x)).map Sum.inr
  | .node f a => .node f (fun j => Sum.inl (a j))

def splice (Q : Problem rank n w) (B : Scheme rank n m k) :
    Graph rank (Fin m) (Address w k) where
  space := (DAG.Space.fin w).union (DAG.Space.fin k)
  read
    | .inl i => substitute B ((DAG.graph Q.nodes).read i)
    | .inr i => ((DAG.graph B.nodes).read i).map Sum.inr

def applied (q : Fin w → Term rank n) (s : Fin k → Term rank m) (P : Tuple rank n m) :
    Address w k → Term rank m
  | .inl i => (q i).sub P
  | .inr i => s i

private theorem right (q : Fin w → Term rank n) (s : Fin k → Term rank m)
    (P : Tuple rank n m) (g : Gate rank (Fin m) (Fin k)) :
    (g.map Sum.inr).term (applied q s P) = g.term s := by cases g <;> rfl

variable {Q : Problem rank n w} {B : Scheme rank n m k} {P : Tuple rank n m}
    {D C : Constraint rank (Fin n)}

theorem splice_denotes {q : Fin w → Term rank n} {s : Fin k → Term rank m}
    (tq : (DAG.graph Q.nodes).Denotes q) (ts : (DAG.graph B.nodes).Denotes s)
    (roots : ∀ i, s (B.roots.get i) = P i) : (splice Q B).Denotes (applied q s P) := by
  rintro (i|j)
  · change (q i).sub P = (substitute B ((DAG.graph Q.nodes).read i)).term _
    rw [tq i]
    cases (DAG.graph Q.nodes).read i with
    | input x => rw [substitute,right,← ts,roots]; rfl
    | node => rfl
  · exact (ts j).trans (right q s P _).symm

theorem read_splice (q : Fin w → Term rank n) (s : Fin k → Term rank m) (P : Tuple rank n m)
    (E : Edges (Fin w)) :
    readEdges (applied q s P) (DAG.left k E) = (readEdges q E).map (Eqn.map P) := by
  simp [readEdges,DAG.left,applied,Eqn.map,Function.comp_def]

variable [DecidableEq S]

def implication (Q : Problem rank n w) (B : Scheme rank n m k) :=
  (splice Q B).verify (DAG.left k Q.assumptions) (DAG.left k Q.goals)

theorem implication_iff (A : Alphabet rank) (rep : Q.Represents D C) (sol : B.Realizes P) :
    implication Q B ↔ Checks D C P := by
  obtain ⟨q,tq,rfl,rfl⟩ := rep
  obtain ⟨s,ts,roots⟩ := sol
  rw [implication,DAG.verify_read A _ (splice_denotes tq ts roots),read_splice,read_splice]
  rfl

theorem implication_ordered (A : Alphabet rank) (h : implication Q B) :
    (DAG.graph Q.nodes).Ordered ∧ (DAG.graph B.nodes).Ordered := by
  have sat := (((splice Q B).verify_iff A _ _).mp h).1
  constructor
  · apply ordered_of_model sat Sum.inl
    intro i j sub
    change _ ∈ (substitute B ((DAG.graph Q.nodes).read j)).children
    cases e : (DAG.graph Q.nodes).read j with
    | input => rw [e] at sub; contradiction
    | node =>
      rw [e] at sub
      obtain ⟨l,rfl⟩ := Gate.children_node.mp sub
      exact Gate.children_node.mpr ⟨l,rfl⟩
  · apply ordered_of_model sat Sum.inr
    intro i j sub
    change _ ∈ (((DAG.graph B.nodes).read j).map Sum.inr).children
    cases e : (DAG.graph B.nodes).read j with
    | input => rw [e] at sub; contradiction
    | node =>
      rw [e] at sub
      obtain ⟨l,rfl⟩ := Gate.children_node.mp sub
      exact Gate.children_node.mpr ⟨l,rfl⟩

end JCA.SampleDAG
