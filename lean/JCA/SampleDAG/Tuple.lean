import JCA.LinearExamples.Small
import JCA.DAG.Certificate

namespace JCA.SampleDAG
open Certificate LinearExamples
open DAG (Table Mask universal get_ofFn)

variable {S : Type} {rank : S → Nat} {n m k : Nat}

/-- A candidate chooses one of k roots for each of n coordinates.
    Its input gates refer to m parameters, independently of n. -/
structure Scheme (rank : S → Nat) (n m k : Nat) where
  nodes : Table rank m k
  roots : Vector (Fin k) n

namespace Scheme
variable (B : Scheme rank n m k) (u : Mask n)

def Realizes (P : Tuple rank n m) :=
  ∃ t, (DAG.graph B.nodes).Denotes t ∧ ∀ i, t (B.roots.get i) = P i

theorem shared {P : Tuple rank n m} (h : B.Realizes P) : Shared P k := by
  obtain ⟨t,g,e⟩ := h
  exact ⟨List.ofFn t,DAG.closed_of_denotes g,
    fun i => List.mem_ofFn.mpr ⟨_,e i⟩,Nat.le_of_eq List.length_ofFn⟩

/-- Mark every gate that avoids x. Inspect only the earlier roots. -/
def earlier (i : Fin n) (x : Fin m) :=
  let allowed := (DAG.graph B.nodes).permitted (fun y => decide (y ≠ x))
  (DAG.Space.fin n).list.all fun j => decide (¬ j < i) || decide (B.roots.get j ∈ allowed)

def freshAt (i : Fin n) : Bool :=
  if u.get i then
    match (DAG.graph B.nodes).read (B.roots.get i) with
    | .input x => B.earlier i x
    | .node .. => false
  else true

def fresh := (DAG.Space.fin n).list.all (B.freshAt u)

theorem earlier_iff {P : Tuple rank n m} (h : B.Realizes P) (base : Tree rank)
    (i : Fin n) (x : Fin m) :
    B.earlier i x ↔ ∀ j, j < i → ¬(P j).occurs x := by
  obtain ⟨t,g,e⟩ := h
  simp only [earlier,DAG.Space.all,Bool.or_eq_true,
    decide_eq_true_eq,DAG.Graph.permitted_iff _ g base,DAG.Graph.Only,e]
  constructor
  · intro test j lt occ
    exact (test j).resolve_left (fun no => no lt) x occ rfl
  · intro test j
    by_cases lt : j < i
    · exact Or.inr fun y occ eq => test j lt (eq ▸ occ)
    · exact Or.inl lt

theorem fresh_iff {P : Tuple rank n m} (h : B.Realizes P) (base : Tree rank) :
    B.fresh u ↔ Fresh (universal u) P := by
  obtain ⟨t,g,e⟩ := h
  rw [fresh,DAG.Space.all,Fresh]
  apply forall_congr'
  intro i
  have root : P i = ((DAG.graph B.nodes).read (B.roots.get i)).term t :=
    (e i).symm.trans (g _)
  rw [freshAt,root]
  cases (DAG.graph B.nodes).read (B.roots.get i) <;>
    cases hi : u.get i <;> simp [hi,universal,DAG.Gate.term,earlier_iff B ⟨t,g,e⟩ base]

section
variable [DecidableEq S]
attribute [local instance] Decision.termEq

def encode (ts : List (Term rank m)) (closed : Closed ts)
    (P : Tuple rank n m) (roots : ∀ i, P i ∈ ts) : Scheme rank n m ts.length :=
  ⟨DAG.encodeNodes ts closed,Vector.ofFn fun i => DAG.number ts (P i) (roots i)⟩

theorem has_scheme {P : Tuple rank n m} (s : Shared P k) :
    ∃ j, j ≤ k ∧ ∃ B : Scheme rank n m j, B.Realizes P := by
  obtain ⟨ts,cl,roots,len⟩ := s
  refine ⟨_,len,encode ts cl P roots,_,DAG.denotes_encode _ cl,?_⟩
  intro i
  simp only [encode,get_ofFn,DAG.get_number]

end
end Scheme
end JCA.SampleDAG
