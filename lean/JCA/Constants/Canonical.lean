import JCA.Constants.Base

namespace JCA.Constants
open Pattern

variable {S H : Type} {rank : S → Nat} {n : Nat}

/-- The first occurrence of a parameter names it. A universal is
    necessarily such a first occurrence. -/
structure Canonical (U : Fin n → Prop) (P : Fin n → Pattern rank (Fin n)) : Prop where
  input : ∀ i, U i → P i = hole i
  origin : ∀ i x, P i = hole x → x ≤ i ∧ P x = hole x

theorem leaf_eq {X : Type} (only : ∀ s, rank s = 0)
    (s : S) (args : Fin (rank s) → Pattern rank X) :
    node s args = lift (atom s (only s)) := by
  rw [atom,lift]
  congr 1
  funext i
  exact False.elim (by have := i.isLt; have := only s; omega)

theorem canonical_fresh (only : ∀ s, rank s = 0) {U : Fin n → Prop}
    {P : Fin n → Pattern rank (Fin n)} (can : Canonical U P) : Fresh U P := by
  intro i ui
  refine ⟨i,can.input i ui,?_⟩
  intro j lt occ
  cases h : P j with
  | hole x =>
    rw [h] at occ
    have eq : i = x := occ
    have := (can.origin _ _ h).1
    omega
  | node s args =>
    rw [h,leaf_eq only] at occ
    exact no_lift _ _ occ

private theorem first (p : Fin n → Prop) (member : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  obtain ⟨i,hi⟩ := member
  induction i using WellFounded.induction (measure (@Fin.val n)).wf with
  | h i ih =>
    by_cases better : ∃ j, p j ∧ j < i
    · obtain ⟨j,hj,lt⟩ := better
      exact ih j lt hj
    · exact ⟨i,hi,fun j hj => by
        have : ¬ j < i := fun lt => better ⟨j,hj,lt⟩
        omega⟩

theorem normalize (only : ∀ s, rank s = 0) (base : Tree rank) {U : Fin n → Prop}
    {P : Fin n → Pattern rank H} (fresh : Fresh U P) :
    ∃ Q : Fin n → Pattern rank (Fin n), Canonical U Q ∧ inst Q = inst P := by
  classical
  let σ (x : H) : Pattern rank (Fin n) :=
    if h : ∃ j, P j = .hole x then hole (first _ h).choose else lift base
  let Q := fun i => (P i).sub σ
  have source (x : H) (i) (e : P i = hole x) :
      ∃ j, Q i = hole j ∧ P j = hole x ∧ (∀ t, P t = hole x → j ≤ t) := by
    have mem : ∃ t, P t = hole x := ⟨i,e⟩
    exact ⟨(first _ mem).choose,by simp only [Q,e,sub,σ,dif_pos mem],(first _ mem).choose_spec⟩
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · intro i ui
    obtain ⟨x,e,before⟩ := fresh i ui
    obtain ⟨j,f,g,min⟩ := source x i e
    have hj := min _ e
    have : ¬ j < i := fun lt => before _ lt (by rw [g]; exact rfl)
    rwa [show j = i by omega] at f
  · intro i x eq
    cases e : P i with
    | node s args =>
      unfold Q at eq
      rw [e,sub] at eq
      contradiction
    | hole y =>
      obtain ⟨j,f,g,min⟩ := source y i e
      obtain rfl : x = j := hole.inj (eq.symm.trans f)
      refine ⟨min _ e,?_⟩
      unfold Q at eq ⊢
      rwa [g,← e]
  · funext v
    apply propext
    constructor
    · rintro ⟨ρ,h⟩
      exact ⟨fun x => (σ x).eval ρ,fun i => (h i).trans (eval_sub ..)⟩
    · rintro ⟨ρ,h⟩
      refine ⟨v,fun i => ?_⟩
      cases e : P i with
      | node s args =>
        unfold Q
        rw [e,leaf_eq only,sub_lift,eval_lift]
        simpa [e,leaf_eq only] using h i
      | hole x =>
        obtain ⟨j,f,g,_⟩ := source x i e
        rw [f,eval,h i,h j,e,g]

end JCA.Constants
