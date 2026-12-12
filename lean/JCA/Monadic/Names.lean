import JCA.Monadic.Bridge

namespace JCA.Monadic
open Words Pattern

variable {S H : Type} {rank : S → Nat} {n : Nat}

theorem in_word (w : List (Letter rank)) (x : H) (p : Pattern rank H) :
    occurs x (spell w p) ↔ occurs x p := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [spell,step,occurs,← ih]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨⟨0,by rw [a.property]; decide⟩,h⟩⟩

theorem in_rebuild (p : Flat rank H) (x : H) :
    occurs x (rebuild p) ↔ p.leaf = .inr x := by
  rw [rebuild,in_word]
  cases p.leaf with
  | inl z =>
    exact ⟨fun ⟨i,_⟩ => nullary z i,fun h => by contradiction⟩
  | inr y => simp [occurs,eq_comm]

theorem in_flat (mono : Mono rank) (p : Pattern rank H) (x : H) :
    occurs x p ↔ (flatten mono p).leaf = .inr x := by
  rw [← in_rebuild,tree_roundtrip]

/-- A coordinate contains at most one parameter, so it can supply that
    name. An unused parameter can be sent to an arbitrary ground tree. -/
theorem number (mono : Mono rank) (base : Tree rank) (P : Fin n → Pattern rank H) :
    ∃ Q : Fin n → Pattern rank (Fin n), inst Q = inst P := by
  classical
  let rename (x : H) : Pattern rank (Fin n) :=
    if h : ∃ i, occurs x (P i) then .hole h.choose else lift base
  let Q := fun i => (P i).sub rename
  refine ⟨Q,?_⟩
  funext g
  apply propext
  constructor
  · rintro ⟨θ,h⟩
    exact ⟨fun x => (rename x).eval θ,fun i => (h i).trans (eval_sub ..)⟩
  · rintro ⟨ρ,h⟩
    let θ (i : Fin n) := match (flatten mono (P i)).leaf with
      | .inl _ => base
      | .inr p => ρ p
    refine ⟨θ,fun i => (h i).trans ?_⟩
    unfold Q
    rw [eval_sub]
    apply congr_eval
    intro x occ
    have yes : ∃ j, occurs x (P j) := ⟨i,occ⟩
    have here := (in_flat mono _ _).mp yes.choose_spec
    simp [rename,dif_pos yes,θ,Pattern.eval,here]

theorem number_fresh (mono : Mono rank) (A : Alphabet rank) (U : Fin n → Prop)
    (P : Fin n → Pattern rank H) (fresh : Fresh U P) :
    ∃ Q : Fin n → Pattern rank (Fin n), inst Q = inst P ∧ Fresh U Q := by
  obtain ⟨Q,same⟩ := number mono A.base P
  refine ⟨Q,same,(presentation_criterion U Q A).2.mp ?_⟩
  obtain ⟨play,legal,ok⟩ := (presentation_criterion U P A).2.mpr fresh
  refine ⟨play,legal,fun x => ?_⟩
  change inst Q (play x)
  rw [same]
  exact ok x

end JCA.Monadic
