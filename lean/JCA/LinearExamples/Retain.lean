import JCA.LinearExamples.Names

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

structure Solution (U : Fin n → Prop) (D C : Constraint rank (Fin n))
    (es : Samples rank (Fin n) B) (P : Tuple rank n m) (η : Inputs rank m) : Prop where
  fresh : Fresh U P
  covers : Covers es (inst P)
  active : Holds (D.map (Eqn.map P)) η
  relevance : ∀ θ, Holds (D.map (Eqn.map P)) θ → Holds (C.map (Eqn.map P)) θ

theorem solution_iff (A : Alphabet rank) :
    (∃ η, Solution U D C es P η) ↔ Fresh U P ∧ Ordinary D C (inst P) ∧ Covers es (inst P) := by
  have iff : Ordinary D C (inst P) ↔ Checks D C P :=
    (show Ordinary D C (inst P) ↔ _ from ⟨fun h => h (),fun h _ => h⟩).trans
      (checks_iff A D C P).symm
  rw [iff,Checks,← check_iff A]
  constructor
  · rintro ⟨η,h⟩
    exact ⟨h.fresh,⟨⟨η,h.active⟩,h.relevance⟩,h.covers⟩
  · rintro ⟨fr,⟨⟨η,d⟩,c⟩,ex⟩
    exact ⟨η,fr,ex,d,c⟩

variable (W : Written D C) (P : Tuple rank n m) (M : List (Term rank m))

def retain := W.nodes.map (sub P) ++ M

theorem written {t} (h : t ∈ W.nodes) : t.sub P ∈ retain W P M :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,h,rfl⟩)

variable {W P M} {f : Term rank m → Term rank m}

theorem syntax_sub (ok : Preserves (retain W P M) f)
    (t : Term rank n) (mem : t ∈ W.nodes) :
    t.sub (f ∘ P) = f (t.sub P) := by
  induction t with
  | hole => rfl
  | node g args ih =>
    rw [sub,sub,ok.node (written W P M mem)]
    congr 1
    funext j
    exact ih j (W.closed mem j)

theorem changed (ok : Preserves (retain W P M) f)
    {E : Constraint rank (Fin n)} (part : Contains W.nodes E) (θ : Inputs rank m) :
    Holds (E.map (Eqn.map (f ∘ P))) θ ↔
    ∀ e ∈ E.map (Eqn.map P), (f e.lhs).eval θ = (f e.rhs).eval θ := by
  simp only [Holds,List.forall_mem_map,Eqn.map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro mem
  rw [syntax_sub ok _ (part e mem).1,syntax_sub ok _ (part e mem).2]

theorem side (ok : Preserves (retain W P M) f)
    (scope : ∀ p x, occurs x (f p) → occurs x p) (fr : Fresh U P) (tr : Protect es P M) :
    Fresh U (f ∘ P) ∧ Covers es (inst (f ∘ P)) := by
  constructor
  · intro i hi
    obtain ⟨j,hj,early⟩ := fr i hi
    exact ⟨j,(congrArg f hj).trans (ok.hole _),fun k lt occ => early k lt (scope _ _ occ)⟩
  · apply tr
    intro ρ
    exact ⟨ρ,fun x _ => by rw [ok.hole,eval],fun h => ok.node (List.mem_append_right _ h)⟩

end JCA.LinearExamples
