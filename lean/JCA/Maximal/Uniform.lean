import JCA.Maximal.Check

namespace JCA.Maximal.Uniform
open Pattern Certificate

variable {S H I B : Type} {rank : S → Nat} {n : Nat}

/-- Alternative activation requirement in the discussion of Example 4.3.
    Each premise must have a public witness for every private input. -/
def Active (D : I → Constraint rank (Fin n)) (E : Constraint rank (Fin n ⊕ B)) :=
  ∀ i (b : B → Tree rank), ∃ g, Holds E (Sum.elim g b) ∧ Holds (D i) g

def Success (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))
    (E : Constraint rank (Fin n ⊕ B)) :=
  Valid U E ∧ Answers D C (projects E) ∧ Active D E

def Accepted (U : Fin n → Prop) (D C : I → Constraint rank (Fin n)) (R : Public rank n) :=
  ∃ (X : Type) (E : Constraint rank (Fin n ⊕ X)), projects E = R ∧ Success U D C E

def IsMax (U : Fin n → Prop) (D C : I → Constraint rank (Fin n)) (R : Public rank n) :=
  Accepted U D C R ∧ ∀ T, Accepted U D C T → Above T R → Above R T

variable {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)} {R : Public rank n}

theorem ordinary (ok : Accepted U D C R) : Admissible U D C R := by
  obtain ⟨X,E,rfl,v,a,_⟩ := ok
  exact ⟨⟨X,E,rfl,v⟩,a⟩

theorem of_maximal (ok : Accepted U D C R) (top : Maximal.IsMax U D C R) : IsMax U D C R :=
  ⟨ok,fun T h => top.2 T (ordinary h)⟩

/-- A visible residual without a public coordinate of its own. -/
def Hidden (P : Tuple rank n H) (p : H) :=
  (∃ i, occurs p (P i)) ∧ ¬ ∃ j, P j = hole p

/-- Exactly the private choices an activation must tolerate. -/
def Compatible (P : Tuple rank n H) (D : I → Constraint rank (Fin n)) :=
  ∀ i (b : H → Tree rank), ∃ θ,
    (∀ p, Hidden P p → θ p = b p) ∧ Holds (D i) (fun j => (P j).eval θ)

theorem fixed {X Y : Type} {σ τ : X → Pattern rank Y} {t : Pattern rank X}
    (same : t.sub σ = t.sub τ) {x : X} (h : occurs x t) : σ x = τ x := by
  induction t with
  | hole y => cases (show x = y from h); exact same
  | node g ps ih =>
    obtain ⟨i,hi⟩ := h
    exact ih i (congrFun (eq_of_heq (Pattern.node.inj same).2) i) hi

variable {E : Constraint rank (Fin n ⊕ B)} {P : Tuple rank n H}
  {μ : Fin n ⊕ B → Pattern rank (Fin n ⊕ B)}
  {σ : H → Pattern rank (Fin n ⊕ B)} {τ : Fin n ⊕ B → Pattern rank H}

/-- An idempotent unifier names each hidden residual by a private
    coordinate. Matching in both directions recovers its original name. -/
theorem private_of_hidden (mgu : MGU E μ)
    (toQ : ∀ i, (P i).sub σ = public μ i) (toP : ∀ i, (public μ i).sub τ = P i)
    {p} (hidden : Hidden P p) :
    ∃ x, σ p = hole (.inr x) ∧ τ (.inr x) = hole p := by
  obtain ⟨⟨i,h⟩,no⟩ := hidden
  have recover : (σ p).sub τ = hole p := by
    apply fixed (t := P i) (σ := fun q => (σ q).sub τ) _ h
    rw [← sub_sub,toQ,toP,sub_id]
  cases e : σ p with
  | node => rw [e] at recover; contradiction
  | hole q =>
    rw [e,sub] at recover
    cases q with
    | inr x => exact ⟨x,rfl,recover⟩
    | inl j =>
      have occ : occurs (.inl j) (public μ i) := by
        rw [← toQ,occurs_sub]
        exact ⟨p,h,by rw [e]; rfl⟩
      have keep : μ (.inl j) = hole (.inl j) :=
        fixed (t := public μ i) ((mgu.idempotent _).trans (sub_id _).symm) occ
      apply False.elim
      apply no
      exact ⟨j,by rw [← toP j,public,keep,sub,recover]⟩

theorem necessary (A : Alphabet rank) (ok : Accepted U D C (inst P)) : Compatible P D := by
  obtain ⟨B,E,same,v,_,active⟩ := ok
  obtain ⟨_,_,win⟩ := v (fun _ => A.base)
  obtain ⟨μ,mgu⟩ := mgu_of_holds (win (fun _ => A.base))
  rw [projects_mgu mgu] at same
  obtain ⟨σ,toQ⟩ := (match_iff A P (public μ)).mp (by rw [same]; exact .refl _)
  obtain ⟨τ,toP⟩ := (match_iff A (public μ) P).mp (by rw [same]; exact .refl _)
  intro i b
  let β := fun x => (τ (.inr x)).eval b
  obtain ⟨g,sol,hd⟩ := active i β
  let θ := fun p => (σ p).eval (Sum.elim g β)
  have eq : (fun j => (P j).eval θ) = g := by
    funext j
    unfold θ
    rw [← eval_sub,toQ]
    exact congrFun (mgu.ground sol) (.inl j)
  refine ⟨θ,?_,by rw [eq]; exact hd⟩
  intro p hidden
  obtain ⟨x,a,c⟩ := private_of_hidden mgu toQ toP hidden
  simp [θ,a,eval,β,c]

end JCA.Maximal.Uniform
