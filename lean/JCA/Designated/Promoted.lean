import JCA.Designated.Guard

namespace JCA.Designated.Ports
open Pattern

variable {S B I : Type} {rank : S → Nat} {n : Nat}
    {U K T : Mask n} {order : Comparison n} [DecidablePred T]
    {E : Matrix rank n B} {R : Read n B}
    {D C : I → System rank n} {pub : Comparison n} {priv : Mask n}

def Tests (U K T : Mask n) (D C : I → System rank n) :=
  ∀ k, K k → ∃ i r, Guarded U T (D i) (C i) r k

theorem necessary (A : Alphabet rank) (tests : Tests U K T D C)
    (s : Solved E) (valid : Leading U T R E) (answers : Answers D C (projects E)) :
    Defined K E := by
  intro k hk
  obtain ⟨i,r,g⟩ := tests k hk
  exact defined A (leading_trailing A valid) s g (answers i).1 (answers i).2

theorem solved_tests (A : Alphabet rank) (tests : Tests U K T D C) :
    LeadAnswer U K order T .strong D C R E ↔ LeadAnswer U K order T .both D C R E := by
  constructor
  · rintro ⟨s,v,a⟩
    have heads := necessary A tests s.1 v a
    exact ⟨⟨weak_of_strong heads s,s⟩,v,a⟩
  · exact fun h => ⟨h.1.2,h.2⟩

/-- Promote all final ports to designated status. The implication in
    the reverse direction uses ordinary relevance to force each key to
    have its own definition. No restriction on reads is needed. -/
theorem promote (A : Alphabet rank) (tests : Tests U K T D C)
    (ports : Final U K T order) :
    LeadAnswer U K order T .both D C R E ↔ LeadAnswer U T order T .both D C R E := by
  constructor
  · rintro ⟨e,v,a⟩
    exact ⟨(both_iff ports (necessary A tests e.2.1 v a)).mp e,v,a⟩
  · rintro ⟨e,v,a⟩
    exact ⟨(both_iff ports (necessary A tests e.2.1 v a)).mpr e,v,a⟩

theorem transfer (A : Alphabet rank) (tests : Tests U K T D C)
    (ports : Final U K T order) :
    HasLead U K order T .both D C pub priv ↔ HasLead U T order T .both D C pub priv := by
  exact ⟨fun ⟨X,F,h⟩ => ⟨X,F,(promote A tests ports).mp h⟩,
    fun ⟨X,F,h⟩ => ⟨X,F,(promote A tests ports).mpr h⟩⟩

theorem same_set (A : Alphabet rank) (tests : Tests U K T D C)
    (ports : Final U K T order) :
    HasLead U T order T .strong D C pub priv ↔ HasLead U T order T .both D C pub priv := by
  rw [← transfer A tests ports,← strong_transfer ports]
  simp only [HasLead,solved_tests A tests]

end JCA.Designated.Ports
