import JCA.Certificate.Projection

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {P C : Constraint rank (Fin n)} {ps : List (Pivot rank (Fin n))}

namespace Plan

variable (A : Plan η) (θ : Inputs rank n)

/-- Equality in a rebuilt equation forces the binding at its endpoint.
    At a fixed root all children are marked, so the next segment along
    the path consists of just one child. -/
theorem force {p q u : Term rank n} {x : Fin n} (h : Linked η A.choices x u p q)
    (eq : (A.project p).eval θ = (A.project q).eval θ) : θ x = (A.project u).eval θ := by
  induction h with
  | left => rwa [hole,eval] at eq
  | right => rw [hole,eval] at eq; exact eq.symm
  | @hop g xs ys ds same mem _ ih =>
    apply ih
    by_cases yes : A.fixed (eval η (node g xs))
    · obtain ⟨w,s⟩ := A.correct _ ds mem
      obtain ⟨i,rfl⟩ := s.singleton (A.children yes)
      rw [A.keep yes,A.keep (same ▸ yes : A.fixed (eval η (node g ys)))] at eq
      simp only [pick_node,pick,dif_pos i.isLt]
      exact congrFun (eq_of_heq (Tree.node.inj eq).2) i
    · rw [A.skip yes,A.skip (same ▸ yes : ¬ A.fixed (eval η (node g ys))),← same] at eq
      exact A.packing.recover (A.correct _) eq ds mem

def accepts (D : Constraint rank (Fin n)) :=
  ∀ e ∈ D, (A.project e.lhs).eval θ = (A.project e.rhs).eval θ

theorem bind_eval (a : Pivot rank (Fin n)) (fixed : (fun x => (a.bind x).eval η) = η)
    (bound : θ a.var = (A.project a.term).eval θ) (p : Term rank n) :
    (A.project (p.sub a.bind)).eval θ = (A.project p).eval θ := by
  rw [A.commutes a.bind fixed,eval_sub]
  congr 1
  funext x
  unfold Pivot.bind
  split
  · rename_i eq
    subst x
    exact bound.symm
  · rw [A.hole,eval]

theorem after (D : Constraint rank (Fin n)) (a : Pivot rank (Fin n))
    (fixed : (fun x => (a.bind x).eval η) = η) (bound : θ a.var = (A.project a.term).eval θ) :
    A.accepts θ (D.map (Eqn.map a.bind)) ↔ A.accepts θ D := by
  simp [accepts,Eqn.map,A.bind_eval θ a fixed bound]

/-- The shortened premise forces every transformed pivot, in sequence. -/
theorem relevance (recall : Recorded η A.choices P ps) (solved : Unifies C (compose ps))
    (holds : A.accepts θ P) : A.accepts θ C := by
  induction recall generalizing C with
  | done =>
    intro e mem
    have eq := solved e mem
    simp only [compose,sub_id] at eq
    rw [eq]
  | @step P a ps e mem linked fixed _ ih =>
    have binding := A.force θ linked (holds e mem)
    rw [← A.after θ C a fixed binding]
    exact ih ((unifies_map C a.bind _).mpr solved) ((A.after θ P a fixed binding).mpr holds)

noncomputable def witness (x : Fin n) : Tree rank :=
  (A.project (lift (η x))).eval η

theorem ground_sub (p : Term rank n) :
    p.sub (fun x => lift (η x)) = (lift (p.eval η) : Term rank n) := by
  induction p <;> simp_all [sub,eval,lift]

theorem witness_eval (p : Term rank n) :
    (A.project p).eval A.witness = (A.project (lift (p.eval η))).eval η := by
  have law := A.commutes (fun x => lift (η x)) (by simp) p
  rw [ground_sub] at law
  rw [law,eval_sub]
  rfl

theorem consistency (h : Holds P η) : A.accepts A.witness P := by
  intro e mem
  rw [A.witness_eval,A.witness_eval,h e mem]

end Plan
end JCA.Certificate
