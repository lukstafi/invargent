import JCA.DAG.Check
import JCA.Decision.Graph

namespace JCA.DAG
open Certificate

variable {S I : Type} {rank : S → Nat} {n m : Nat}
variable {D C : Constraint rank (Fin n)}

/-- Numbering a list of shared terms is needed only when *producing* a
    graph. The verifier receives all its pointers explicitly. -/
def number [DecidableEq I] (ts : List I) (t : I) (h : t ∈ ts) : Fin ts.length :=
  match e : ts.finIdxOf? t with
  | some i => i
  | none => False.elim (List.finIdxOf?_eq_none_iff.mp e h)

@[simp] theorem get_number [DecidableEq I] (ts : List I) (t : I) (h : t ∈ ts) :
    ts.get (number ts t h) = t := by
  unfold number
  split
  · rename_i e; exact (List.finIdxOf?_eq_some_iff.mp e).1
  · rename_i e; exact False.elim (List.finIdxOf?_eq_none_iff.mp e h)

section
variable [DecidableEq S] (ts : List (Term rank n)) (closed : Closed ts)
attribute [local instance] Decision.termEq

def encodeGate (ts : List (Term rank n)) (closed : Closed ts) :
    (t : Term rank n) → t ∈ ts → Gate rank (Fin n) (Fin ts.length)
  | .hole x, _ => .input x
  | .node f a, h => .node f (fun i => number ts (a i) (closed h i))

theorem term_gate (t : Term rank n) (h : t ∈ ts) :
    (encodeGate ts closed t h).term ts.get = t := by
  cases t with
  | hole => rfl
  | node f a =>
    rw [encodeGate,Gate.term]
    exact congrArg (Pattern.node f) (funext fun i => get_number ts (a i) _)

def encodeNodes (ts : List (Term rank n)) (closed : Closed ts) :=
  tableOf (fun i => encodeGate ts closed (ts.get i) (ts.get_mem i))

theorem denotes_encode : (graph (encodeNodes ts closed)).Denotes ts.get := by
  intro i
  rw [encodeNodes,read_tableOf,term_gate]

def encodeEdges (E : Constraint rank (Fin n)) (h : Contains ts E) : Edges (Fin ts.length) :=
  E.attach.map fun e =>
    (number ts e.val.lhs (h _ e.property).1,number ts e.val.rhs (h _ e.property).2)

@[simp] theorem read_encode (E : Constraint rank (Fin n)) (h : Contains ts E) :
    readEdges ts.get (encodeEdges ts E h) = E := by
  simp only [readEdges,encodeEdges,List.map_map,Function.comp_def,get_number]
  simp

def encodeProblem (W : Written D C) : Problem rank n W.nodes.length :=
  ⟨encodeNodes _ W.closed,encodeEdges _ D W.premise,encodeEdges _ C W.goal⟩

theorem represents_encode (W : Written D C) : (encodeProblem W).Represents D C :=
  ⟨_,denotes_encode _ W.closed,read_encode _ D W.premise,read_encode _ C W.goal⟩

def encodePlan (ts : List (Term rank n)) (closed : Closed ts)
    (b : Bodies rank n) (h : ∀ i, b i ∈ ts) : Plan rank n ts.length :=
  ⟨encodeNodes ts closed,Vector.ofFn fun i => number ts (b i) (h i)⟩

theorem realizes_encode (b : Bodies rank n) (h : ∀ i, b i ∈ ts) :
    (encodePlan ts closed b h).Realizes b := by
  refine ⟨_,denotes_encode ts closed,fun i => ?_⟩
  simp only [encodePlan,get_ofFn,get_number]

end

theorem closed_of_denotes {G : Graph rank (Fin n) (Fin m)} {t : Fin m → Term rank n}
    (rep : G.Denotes t) : Closed (List.ofFn t) := by
  intro g a h j
  obtain ⟨i,e⟩ := List.mem_ofFn.mp h
  rw [rep i] at e
  generalize G.read i = cell at e
  cases cell with
  | input => cases e
  | node f b =>
    rw [Gate.term] at e
    cases e
    exact List.mem_ofFn.mpr ⟨b j,rfl⟩

theorem contains_read (t : Fin m → Term rank n) (E : Edges (Fin m)) :
    Contains (List.ofFn t) (readEdges t E) := by
  intro e h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact ⟨List.mem_ofFn.mpr ⟨p.1,rfl⟩,List.mem_ofFn.mpr ⟨p.2,rfl⟩⟩

/-- The abstract and concrete measures agree even when some nodes are
    duplicates or unreachable. -/
theorem Problem.Represents.written {P : Problem rank n m} (rep : P.Represents D C) :
    ∃ W : Written D C, W.nodes.length = m := by
  obtain ⟨t,h,rfl,rfl⟩ := rep
  exact ⟨⟨List.ofFn t,closed_of_denotes h,contains_read t _,contains_read t _⟩,List.length_ofFn⟩

theorem Plan.Realizes.small {B : Plan rank n m} {b : Bodies rank n} (rep : B.Realizes b) :
    Small b m := by
  obtain ⟨t,h,e⟩ := rep
  refine ⟨_,closed_of_denotes h,fun i => ?_,Nat.le_of_eq List.length_ofFn⟩
  exact List.mem_ofFn.mpr ⟨_,e i⟩

end JCA.DAG
