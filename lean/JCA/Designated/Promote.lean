import JCA.Designated.Strong

namespace JCA.Designated.Ports
open Pattern Certificate

variable {S B : Type} {rank : S → Nat} {n : Nat}
    {U K T : Mask n} {order : Comparison n} {E : Matrix rank n B}

/-- Each newly designated coordinate lies at or beyond every universal
    in the comparison used for escape. -/
def Final (U K T : Mask n) (order : Comparison n) :=
  (∀ i, K i → T i) ∧ ∀ i, T i → ¬ K i → ∀ u, U u → order u i

theorem strong_iff (ports : Final U K T order) :
    Strong U K order E ↔ Strong U T order E := by
  constructor
  · rintro ⟨solved,h⟩
    refine ⟨solved,?_⟩
    intro e m i hi head u hu occ
    by_cases key : K i
    · exact h e m i key head u hu occ
    · exact ports.2 i hi key u hu
  · exact fun h => ⟨h.1,fun e m i hi => h.2 e m i (ports.1 i hi)⟩

theorem weak (ports : Final U K T order) (old : Weak U K order E) :
    Weak U T order E := by
  intro e m
  rcases old e m with s | v
  · left
    rintro ⟨i,hi,hit⟩ u hu o
    by_cases key : K i
    · obtain ⟨j,hj,uses,allowed⟩ := s ⟨i,key,hit⟩ u hu o
      exact ⟨j,ports.1 j hj,uses,allowed⟩
    · exact ⟨i,hi,hit,ports.2 i hi key u hu⟩
  · exact .inr v

def Defined (K : Mask n) (E : Matrix rank n B) :=
  ∀ k, K k → some (.inl k) ∈ E.map head?

theorem weak_of_strong (defined : Defined K E) (s : Strong U K order E) :
    Weak U K order E := by
  intro e m
  left
  rintro ⟨k,hk,h⟩ u hu o
  refine ⟨k,hk,h,s.2 e m k hk ?_ u hu o⟩
  rcases (uses_iff ..).mp h with l | r
  · obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp (s.1.2 e m).1
    rw [(head_iff ..).mp eq] at l
    exact eq.trans (congrArg some (Eq.symm l))
  · exact ((s.1.2 e m).2 _ ((mem_vars ..).mpr r) (defined k hk)).elim

/-- When each old key has a definition, the old and enlarged tests
    coincide on solved answers. This includes the conjunction of both
    tests, despite the asymmetric promotion rule for weak escape. -/
theorem both_iff (ports : Final U K T order) (defined : Defined K E) :
    Escape U K order .both E ↔ Escape U T order .both E := by
  constructor
  · exact fun h => ⟨weak ports h.1,(strong_iff ports).mp h.2⟩
  · intro h
    have s := (strong_iff ports).mpr h.2
    exact ⟨weak_of_strong defined s,s⟩

variable {I : Type} [DecidablePred T] {pub : Comparison n} {priv : Mask n}
    {D C : I → System rank n}

theorem strong_transfer (ports : Final U K T order) :
    HasLead U K order T .strong D C pub priv ↔ HasLead U T order T .strong D C pub priv := by
  simp only [HasLead,LeadAnswer,Escape,strong_iff ports]

end JCA.Designated.Ports
