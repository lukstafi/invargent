import JCA.Designated.Support

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    (P : Plan η)

noncomputable def projectEq (e : Eqn rank (Fin n)) : Eqn rank (Fin n) :=
  ⟨P.project e.lhs,P.project e.rhs⟩

noncomputable def project (E : System rank n) := E.map (projectEq P)

theorem project_holds (E : System rank n) (t : Inputs rank n) :
    Holds (project P E) t ↔ P.accepts t E := by
  simp only [project,Holds,List.forall_mem_map,projectEq,Plan.accepts]

private theorem wins_of_projection {V : Bodies rank n} {I : Information (Fin n)}
    {E : System rank n} (a : Tree rank) (scope : I.Scope V)
    (fixed : ∀ i, (V i).sub V = V i) (unifies : Unifies E V) : I.Wins E := by
  let G : System rank n := (names n).map fun i => ⟨hole i,V i⟩
  have mgu : MGU G V := by
    constructor
    · intro e m
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact (fixed i).symm
    · intro Y σ h i
      exact (h _ (List.mem_map.mpr ⟨i,mem_names _,rfl⟩)).symm
  obtain ⟨Q,ok,win⟩ := Information.term_of_scope a mgu scope
  refine Information.realize ok ?_
  intro e m
  have eq : (fun i => (V i).sub Q) = Q := funext (mgu.factors win)
  exact (show e.lhs.sub Q = e.rhs.sub Q by
    calc
      _ = (e.lhs.sub V).sub Q := by rw [sub_sub,eq]
      _ = (e.rhs.sub V).sub Q := by rw [unifies e m]
      _ = _ := by rw [sub_sub,eq])

/-- One joint valuation is enough to transport an independent validity
    game. Project its MGU, which is fixed at that valuation. This yields
    an idempotent unifier sufficient to win the projected game. -/
theorem project_wins (A : Alphabet rank) {E : System rank n} {I : Information (Fin n)}
    (active : Holds E η) (ok : I.Wins E) : I.Wins (project P E) := by
  obtain ⟨μ,mgu⟩ := mgu_of_holds active
  have scope := Information.necessary A mgu ok
  have fix := mgu.ground active
  let V := fun i => P.project (μ i)
  refine wins_of_projection (V := V) A.base ?_ ?_ ?_
  · intro i hi
    obtain ⟨p,holeP,uniq,sees⟩ := scope i hi
    have copy (j) (hj : I.source j) : V j = μ j := by
      obtain ⟨q,eq,_⟩ := scope j hj
      simp only [V,eq,P.hole]
    exact ⟨p,(copy i hi).trans holeP,
      fun j hj e => uniq j hj ((copy j hj).symm.trans e),
      fun x hx occ => sees x hx (P.scope _ _ occ)⟩
  · intro i
    exact (P.commutes μ fix (μ i)).symm.trans (congrArg _ (mgu.idempotent _))
  · intro a m
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp m
    exact (P.commutes μ fix e.lhs).symm.trans
      ((congrArg P.project (mgu.unifies e mem)).trans (P.commutes μ fix e.rhs))

end JCA.Designated
