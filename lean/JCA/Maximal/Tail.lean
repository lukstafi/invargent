import JCA.Maximal.Equations

namespace JCA.Maximal
open Pattern

variable {S I X Y : Type} {rank : S → Nat} {n : Nat}

/-- The weaker reading Q X. ∃ B. E(X,B), phrased directly on the
    public relation. -/
def TailValid (U : Fin n → Prop) (R : Public rank n) :=
  ∃ play, Legal U play ∧ ∀ t, R (play t)

variable {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)}
  {R : Public rank n} {E : Constraint rank (Fin n ⊕ X)}

theorem tail_of_valid (base : Tree rank) (h : Valid U E) : TailValid U (projects E) := by
  obtain ⟨play,legal,win⟩ := h (fun _ => base)
  exact ⟨play,legal,fun t => ⟨_,win t⟩⟩

theorem tail_iff (A : Alphabet rank) :
    Admissible U D C R ↔
      (∃ (B : Type) (F : Constraint rank (Fin n ⊕ B)), projects F = R) ∧
        TailValid U R ∧ Answers D C R := by
  constructor
  · rintro ⟨⟨B,F,rfl,v⟩,a⟩
    exact ⟨⟨B,F,rfl⟩,tail_of_valid A.base v,a⟩
  · rintro ⟨⟨B,F,rfl⟩,⟨play,legal,win⟩,a⟩
    obtain ⟨P,h⟩ := presents_of_sat (win (fun _ => A.base))
    rw [h.eq] at a ⊢
    have wins : Wins U P := ⟨play,legal,fun t => (h _).mp (win t)⟩
    exact (admissible_iff A _).mpr ⟨(presentation_criterion U _ A).2.mp wins,a⟩

/-- Maximality compares with every successful presentation in the tail
    reading, even when those very equations fail leading validity. -/
theorem tail_max_iff (A : Alphabet rank) :
    IsMax U D C (projects E) ↔
      TailValid U (projects E) ∧ Answers D C (projects E) ∧
      ∀ (B : Type) (F : Constraint rank (Fin n ⊕ B)),
        TailValid U (projects F) → Answers D C (projects F) →
        Above (projects F) (projects E) → Above (projects E) (projects F) := by
  constructor
  · rintro ⟨v,max⟩
    obtain ⟨_,t,a⟩ := (tail_iff A).mp v
    exact ⟨t,a,fun B F h ok => max _ ((tail_iff A).mpr ⟨⟨B,F,rfl⟩,h,ok⟩)⟩
  · rintro ⟨v,a,max⟩
    refine ⟨(tail_iff A).mpr ⟨⟨X,E,rfl⟩,v,a⟩,?_⟩
    intro T ok
    obtain ⟨⟨B,F,rfl⟩,t,b⟩ := (tail_iff A).mp ok
    exact max B F t b

theorem tail_success [DecidableEq S] [DecidableEq X] [DecidablePred U]
    (rows : List I) (base : Tree rank) (A : Alphabet rank) (all : ∀ i, i ∈ rows)
    (valid : TailValid U (projects E)) (ans : Answers D C (projects E)) :
    ∃ result, maximize U rows D C base E = some result ∧ result ≠ [] ∧
      Solutions U D C (projects E) result := by
  obtain ⟨play,legal,win⟩ := valid
  obtain ⟨result,h⟩ := Option.isSome_iff_exists.mp ((consistent_iff U rows D C base E).mpr
    ⟨_,win (fun _ => base)⟩)
  have cert := maximize_spec U rows D C base E A all h
  exact ⟨_,h,cert.nonempty ((tail_iff A).mpr ⟨⟨X,E,rfl⟩,⟨play,legal,win⟩,ans⟩),cert⟩

end JCA.Maximal
