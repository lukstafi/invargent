import JCA.Direct.Graph
import JCA.Monadic.Reduction

namespace JCA.Direct
open Monadic Words

variable {S I : Type} {rank : S → Nat} {n : Nat}
    (mono : Mono rank) (U : Fin n → Prop) [DecidablePred U]
    (tips : Tips rank n) (μ : Fin n → List (Letter rank))

def vertex : Leaf (Const rank) (Fin n) → Vertex (Const rank) n
  | .inl c => .inl (.inl c)
  | .inr x => .inr x

def arcs (es : Constraint rank (Fin n)) : Arcs (Const rank) n :=
  es.map fun e => (vertex (flatten mono e.lhs).leaf,vertex (flatten mono e.rhs).leaf)

def instanceRows (es : Constraint rank (Fin n)) :=
  realize μ (fun _ => []) (rows U tips mono es)

theorem projection (es : Constraint rank (Fin n)) :
    edges (instanceRows mono U tips μ es) = projected tips (arcs mono es) := by
  have eq (t : Flat rank (Fin n)) :
      (encode U tips t).leaf = projectsTo tips (vertex t.leaf) := by
    obtain ⟨w,c|x⟩ := t <;> rfl
  simp only [edges,instanceRows,realize,rows,side,expand,List.map_map,
    Function.comp_def,projected,arcs,Prod.map,eq]

variable [DecidableEq S] (D C : I → Constraint rank (Fin n))

def Works (i : I) (σ : Fin n → List (Letter rank)) :=
  Match σ (instanceRows mono U tips μ (D i)) ∧
  Match σ (instanceRows mono U tips μ (C i))

theorem answer_iff (A : Alphabet rank) :
    Answers D C (inst (tuple U tips μ)) ↔
      ∀ i, GraphOK tips (arcs mono (D i)) (arcs mono (C i)) ∧
        ∃ σ, Works mono U tips μ D C i σ := by
  obtain ⟨base,other,ne⟩ := two mono A
  rw [answers_iff U tips μ mono D C (fun _ => [])]
  apply forall_congr'
  intro i
  rw [valid_iff base other ne,and_left_comm]
  unfold GraphOK
  rw [← projection mono U tips μ,← projection mono U tips μ]
  exact and_assoc.symm

theorem canonical (A : Alphabet rank) :
    HasPrefixAnswer U D C ↔
    ∃ tips μ, admissible U tips ∧
      ∀ i, GraphOK tips (arcs mono (D i)) (arcs mono (C i)) ∧
        ∃ σ, Works mono U tips μ D C i σ := by
  rw [prefix_patterns U A]
  constructor
  · rintro ⟨H,P,fresh,ans⟩
    obtain ⟨Q,same,ok⟩ := number_fresh mono A U P fresh
    rw [← same] at ans
    obtain ⟨l,w,allowed,rfl⟩ := as_tuple U mono ok
    exact ⟨l,w,allowed,(answer_iff mono U l w D C A).mp ans⟩
  · rintro ⟨l,w,allowed,h⟩
    exact ⟨_,_,(test_iff U l w).mp allowed,(answer_iff mono U l w D C A).mpr h⟩

end JCA.Direct
