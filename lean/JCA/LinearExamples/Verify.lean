import JCA.LinearExamples.Small
import JCA.Decision.Semi

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

def join (P : Tuple rank n m) (e : Fin n → Pattern rank B) :
    Constraint rank (Fin m ⊕ B) :=
  (names n).map fun i =>
    ⟨(P i).sub (hole ∘ Sum.inl),(e i).sub (hole ∘ Sum.inr)⟩

theorem join_iff (P : Tuple rank n m) (e : Fin n → Pattern rank B) :
    (∃ θ, Holds (join P e) θ) ↔ ∃ v, inst P v ∧ inst e v := by
  simp only [join,Holds,List.forall_mem_map,mem_names,forall_const,eval_sub,
    Function.comp_apply,eval]
  constructor
  · rintro ⟨θ,h⟩
    exact ⟨_,⟨θ ∘ Sum.inl,fun _ => rfl⟩,θ ∘ Sum.inr,h⟩
  · rintro ⟨v,⟨ρ,h⟩,σ,t⟩
    exact ⟨Sum.elim ρ σ,fun i => (h i).symm.trans (t i)⟩

variable [DecidableEq S] [DecidableEq B]

def accepts (es : Samples rank (Fin n) B) (P : Tuple rank n m) :=
  es.all fun e => (Decision.unify (join P e)).isSome

theorem accepts_iff (base : Tree rank) (es : Samples rank (Fin n) B)
    (P : Tuple rank n m) : accepts es P = true ↔ Covers es (inst P) := by
  simp only [accepts,List.all_eq_true,Decision.unify_iff base,join_iff,Covers]

variable (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))
    (es : Samples rank (Fin n) B)

def verify (P : Tuple rank n m) :=
  Decision.Finite.scope U P &&
    Decision.check (D.map (Eqn.map P)) (C.map (Eqn.map P)) && accepts es P

theorem verify_iff (A : Alphabet rank) (P : Tuple rank n m) :
    verify U D C es P = true ↔ Fresh U P ∧ Ordinary D C (inst P) ∧ Covers es (inst P) := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Decision.Finite.scope_iff,
    Decision.check_correct A,check_iff A,accepts_iff A.base,and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    (checks_iff A D C P).trans ⟨fun h _ => h,fun h => h ()⟩

theorem verified (A : Alphabet rank) (ok : verify U D C es P = true) :
    let E := Decision.Finite.emit U P
    Valid U E ∧ Ordinary D C (projects E) ∧ Covers es (projects E) := by
  obtain ⟨fr,rest⟩ := (verify_iff U D C es A P).mp ok
  simp only [Decision.Finite.emit_eq U P fr,(presentation_exact U P).eq]
  exact ⟨presentation_valid _ _ fr,rest⟩

end JCA.LinearExamples
