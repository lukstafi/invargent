import JCA.RationalMGU.Base

namespace JCA.Rational.Sound

variable {S T X Y : Type} {r : S → Nat} {rank : T → Nat}
    (emb : S → T) (same : ∀ f, rank (emb f) = r f)

def term : Pattern r X → Pattern rank X
  | .hole x => .hole x
  | .node f args => .node (emb f) (fun i => term (args (Fin.cast (same f) i)))

def map (D : Constraint r X) :=
  D.map fun e => (⟨term emb same e.lhs,term emb same e.rhs⟩ : Eqn rank X)

theorem term_sub (p : Pattern r X) (σ : X → Pattern r Y) :
    term emb same (p.sub σ) = (term emb same p).sub (fun x => term emb same (σ x)) := by
  induction p <;> simp_all only [term,Pattern.sub]

theorem map_sub (D : Constraint r X) (σ : X → Pattern r Y) :
    map emb same (D.map (Eqn.map σ)) =
      (map emb same D).map (Eqn.map (fun x => term emb same (σ x))) := by
  simp only [map,List.map_map,Function.comp_def,Eqn.map,term_sub]

theorem map_iff (D : Constraint r X) (v : X → Tree rank) :
    Holds (map emb same D) v ↔
      ∀ e ∈ D, eval v (term emb same e.lhs) = eval v (term emb same e.rhs) := by
  simp only [Holds,map,List.forall_mem_map]

theorem eval_term_sub (v : Y → Tree rank) (p : Pattern r X) (σ : X → Pattern r Y) :
    eval v (term emb same (p.sub σ)) =
      eval (fun x => eval v (term emb same (σ x))) (term emb same p) := by
  rw [term_sub,eval_sub]

end JCA.Rational.Sound
