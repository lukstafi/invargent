import JCA.BinaryCode.Wide.Colour
import JCA.BinaryCode.Wide.Image
import JCA.BinaryCode.RoundTrip

namespace JCA.BinaryCode.Branching
open RationalReplay RationalWire

variable {S X H : Type} {r : S → Nat} (L : Branching r)

theorem holds_encode {E : Constraint bit X} {v : X → B}
    (h : Rational.Holds E v) : Rational.Holds (L.map E) (L.encode ∘ v) := by
  intro e mem
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp mem
  simp only [L.encode_term,h s m]

theorem holds_read (E : Constraint bit X) (v : X → Rational.Tree r) :
    Rational.Holds (L.map E) v ↔ ∀ c, Rational.Holds E (L.read c ∘ v) := by
  constructor
  · intro h c e m
    rw [← L.read_term,← L.read_term]
    exact congrArg _ (h _ (List.mem_map.mpr ⟨e,m,rfl⟩))
  · intro h e mem
    obtain ⟨s,m,rfl⟩ := List.mem_map.mp mem
    apply L.agree
    intro c
    simp only [L.read_term,h c s m]

theorem holds_decode {E : Constraint bit X} {v : X → Rational.Tree r}
    (h : Rational.Holds (L.map E) v) : Rational.Holds E (L.decode ∘ v) := by
  intro e m
  rw [← L.decode_term,← L.decode_term]
  exact congrArg _ (h _ (List.mem_map.mpr ⟨e,m,rfl⟩))

theorem lift_witness {D : Constraint bit X} {E : Constraint bit (X ⊕ H)} {v : X → B}
    (h : Rational.projects E v) (d : Rational.Holds D v) :
    Rational.projects (L.map E) (L.encode ∘ v) ∧ Rational.Holds (L.map D) (L.encode ∘ v) := by
  obtain ⟨w,ok⟩ := h
  refine ⟨⟨L.encode ∘ w,?_⟩,L.holds_encode d⟩
  rw [show Sum.elim (L.encode ∘ v) (L.encode ∘ w) = L.encode ∘ Sum.elim v w from
    funext (fun i => by cases i <;> rfl)]
  exact L.holds_encode ok

/-- Any particular finite system of equations is an answer to the
    binary row exactly when its widening is an answer to the widened row.
    Hidden variables and arbitrary target valuations are allowed. -/
theorem satisfies_iff (D C : Constraint bit X) (E : Constraint bit (X ⊕ H)) :
    Satisfies (L.map D) (L.map C) (Rational.projects (L.map E)) ↔
      Satisfies D C (Rational.projects E) := by
  constructor
  · rintro ⟨⟨v,⟨w,ok⟩,d⟩,rel⟩
    refine ⟨⟨L.decode ∘ v,⟨L.decode ∘ w,?_⟩,L.holds_decode d⟩,?_⟩
    · rw [show Sum.elim (L.decode ∘ v) (L.decode ∘ w) = L.decode ∘ Sum.elim v w from
        funext (fun i => by cases i <;> rfl)]
      exact L.holds_decode ok
    · intro u p q
      have a := L.lift_witness p q
      have b := L.holds_decode (rel _ a.1 a.2)
      simpa only [Function.comp_def,decode_encode] using b
  · rintro ⟨⟨v,p,d⟩,rel⟩
    refine ⟨⟨_,L.lift_witness p d⟩,?_⟩
    rintro u ⟨w,ok⟩ h
    apply (L.holds_read C u).mpr
    intro c
    apply rel _ _ ((L.holds_read D u).mp h c)
    refine ⟨L.read c ∘ w,?_⟩
    rw [show Sum.elim (L.read c ∘ u) (L.read c ∘ w) = L.read c ∘ Sum.elim u w from
      funext (fun i => by cases i <;> rfl)]
    exact (L.holds_read E _).mp ok c

theorem infinite_iff (D C : Constraint bit X) (E : Constraint bit (X ⊕ H)) :
    Infinite.Satisfies (L.map D) (L.map C) (Infinite.projects (L.map E)) ↔
      Infinite.Satisfies D C (Infinite.projects E) := by
  rw [Infinite.satisfies_iff,Infinite.satisfies_iff,L.satisfies_iff]

theorem packed_iff (P : Plain bit X) (e : Eqn bit (X ⊕ H)) :
    (∀ b, Satisfies [(L.widen P).D b] [(L.widen P).C b]
      (Rational.projects [L.equation e])) ↔
    (∀ b, Satisfies [P.D b] [P.C b] (Rational.projects [e])) :=
  forall_congr' (fun b => L.satisfies_iff [P.D b] [P.C b] [e])

theorem yes {P : Plain bit X} (h : P.Yes) : (L.widen P).Yes := by
  obtain ⟨H,E,sol⟩ := h
  exact ⟨H,L.map E,fun b => (L.satisfies_iff [P.D b] [P.C b] E).mpr (sol b)⟩

end JCA.BinaryCode.Branching
