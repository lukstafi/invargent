import JCA.SampleDAG.Implication

namespace JCA.SampleDAG
open LinearExamples Certificate
open DAG (Graph Gate Address Edges)

variable {S X Y I J : Type} {rank : S → Nat} {n m b k l : Nat}

/-- Tag names as well as addresses. An example blank never aliases
    an answer parameter that happens to have the same number. -/
def tag (name : X → Y) (addr : I → J) : Gate rank X I → Gate rank Y J
  | .input x => .input (name x)
  | .node f a => .node f (fun i => addr (a i))

theorem tag_child (name : X → Y) (addr : I → J) {g : Gate rank X I} {i : I}
    (h : i ∈ g.children) : addr i ∈ (tag name addr g).children := by
  cases g with
  | input => contradiction
  | node =>
    obtain ⟨j,rfl⟩ := Gate.children_node.mp h
    exact Gate.children_node.mpr ⟨j,rfl⟩

variable (B : Scheme rank n m k) (E : Scheme rank n b l)

def combined : Graph rank (Fin m ⊕ Fin b) (Address k l) where
  space := (DAG.Space.fin k).union (DAG.Space.fin l)
  read
    | .inl i => tag Sum.inl Sum.inl ((DAG.graph B.nodes).read i)
    | .inr i => tag Sum.inr Sum.inr ((DAG.graph E.nodes).read i)

def alignment : Edges (Address k l) :=
  List.ofFn fun i => (.inl (B.roots.get i),.inr (E.roots.get i))

theorem aligned (v : Address k l → Tree rank) :
    DAG.Satisfied (alignment B E) v ↔
      ∀ i, v (.inl (B.roots.get i)) = v (.inr (E.roots.get i)) := by
  simp [DAG.Satisfied,alignment,List.mem_ofFn]

variable {B E} {P : Tuple rank n m} {e : Tuple rank n b}

private def values (s : Fin k → Term rank m) (t : Fin l → Term rank b)
    (σ : Fin m ⊕ Fin b → Tree rank) : Address k l → Tree rank :=
  Sum.elim (fun i => (s i).eval (σ ∘ Sum.inl)) (fun j => (t j).eval (σ ∘ Sum.inr))

private theorem assigns {s : Fin k → Term rank m} {t : Fin l → Term rank b}
    (hs : (DAG.graph B.nodes).Denotes s) (ht : (DAG.graph E.nodes).Denotes t)
    (σ : Fin m ⊕ Fin b → Tree rank) :
    (combined B E).Assigns σ (values s t σ) := by
  rintro (i|i)
  · refine ((hs.assigns (σ ∘ Sum.inl)) i).trans ?_
    change _ = (tag Sum.inl Sum.inl ((DAG.graph B.nodes).read i)).value _ _
    cases (DAG.graph B.nodes).read i <;> rfl
  · refine ((ht.assigns (σ ∘ Sum.inr)) i).trans ?_
    change _ = (tag Sum.inr Sum.inr ((DAG.graph E.nodes).read i)).value _ _
    cases (DAG.graph E.nodes).read i <;> rfl

/-- Check whether the two tuples have a common ground instance.
    Each invocation starts from a new set of root equalities. -/
def matchesRow [DecidableEq S] (B : Scheme rank n m k) (E : Scheme rank n b l) :=
  (combined B E).verify (alignment B E) []

theorem matchesRow_iff [DecidableEq S] (A : Alphabet rank)
    (sol : B.Realizes P) (rep : E.Realizes e) :
    matchesRow B E ↔ ∃ v, inst P v ∧ inst e v := by
  obtain ⟨s,hs,left⟩ := sol
  obtain ⟨t,ht,right⟩ := rep
  rw [matchesRow,DAG.Graph.verify_iff _ A]
  constructor
  · rintro ⟨⟨σ,v,h⟩,_⟩
    have eq := (aligned B E v).mp h.active
    rw [h.gates.unique (assigns hs ht σ)] at eq
    simp only [values,Sum.elim_inl,Sum.elim_inr,left,right] at eq
    exact ⟨_,⟨σ ∘ Sum.inl,fun _ => rfl⟩,σ ∘ Sum.inr,eq⟩
  · rintro ⟨v,⟨η,x⟩,ρ,y⟩
    refine ⟨⟨Sum.elim η ρ,_,assigns hs ht _,(aligned ..).mpr ?_⟩,by
      intro _ _ _
      simp [DAG.Satisfied]⟩
    intro i
    change (s _).eval η = (t _).eval ρ
    rw [left,right,← x,← y]

theorem matchesRow_ordered [DecidableEq S] (A : Alphabet rank) (h : matchesRow B E) :
    (DAG.graph E.nodes).Ordered := by
  apply ordered_of_model ((((combined B E).verify_iff A _ _).mp h).1) Sum.inr
  intro i j sub
  exact tag_child Sum.inr Sum.inr sub

end JCA.SampleDAG
