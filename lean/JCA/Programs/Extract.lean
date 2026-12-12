import JCA.Programs.Forward

namespace JCA.Programs.Program
open Pattern

variable {S X B H : Type} {r : S → Nat} {P : Program r X}
    {F : Constraint P.rank (P.Id ⊕ B)}

/-- Expose the answer through the fit tuple of the first clause. -/
noncomputable def extract (P : Program r X) (Q : P.Id → P.Term H) (x : X) :=
  Q (P.pos (.fit false x))

theorem realize (ok : P.Solution F) :
    ∃ Q : P.Id → P.Term (P.Id ⊕ B), Presents F Q ∧ Fresh P.univ Q := by
  obtain ⟨v,f,_,_⟩ := P.live ok false
  obtain ⟨Q,pres⟩ := presents_of_sat f
  have valid := (P.solution_iff _).mp ok
  have wins := presented_wins P.univ Q P.R ⟨_,_,pres,valid.1⟩
  exact ⟨Q,pres,(presentation_criterion _ _ P.alphabet).2.mp wins⟩

theorem argument (ok : P.Solution F) {Q : P.Id → P.Term H} (pres : Presents F Q)
    {v : P.Valuation} (h : projects F v) :
    ∃ g, inst (P.extract Q) g ∧ v (P.pos .arg) = P.T g := by
  have fit := ((P.solution_iff _).mp ok).2 (.fit false)
  have ty := (P.fit_iff _ _).mp (fit.2 _ h (P.fit_true _ _))
  obtain ⟨θ,e⟩ := (pres v).mp h
  exact ⟨fun x => v (P.pos (.fit false x)),⟨θ,fun x => e _⟩,ty.symm⟩

/-- Changing the opening variables leaves all early indices alone.
    This lets the reverse proof open a particular constructor at a
    particular instance of the domain. -/
theorem arbitrary_opening (ok : P.Solution F) {Q : P.Id → P.Term H} (pres : Presents F Q)
    (fresh : Fresh P.univ Q) {g : P.Indices} (q : inst (P.extract Q) g) (u : P.Valuation) :
    ∃ v, projects F v ∧ v (P.pos .arg) = P.T g ∧ ∀ j, P.univ j → v j = u j := by
  obtain ⟨ρ,instQ⟩ := q
  let θ := assign P.univ Q ρ u
  let v := fun j => (Q j).eval θ
  have f : projects F v := (pres _).mpr ⟨θ,fun _ => rfl⟩
  have legal := legal_assign P.univ Q fresh ρ
  refine ⟨v,f,?_,legal.1 u⟩
  have fit := ((P.solution_iff _).mp ok).2 (.fit false)
  have ty := (P.fit_iff _ _).mp (fit.2 _ f (P.fit_true _ _))
  rw [← ty]
  apply (P.T_inj).mpr
  funext x
  apply Eq.trans _ (instQ x).symm
  apply congr_eval
  intro p hp
  unfold θ assign
  split
  · rename_i found
    obtain ⟨univ,e⟩ := found.choose_spec
    obtain ⟨q,eq,absent⟩ := fresh _ univ
    have same := Pattern.hole.inj (eq.symm.trans e)
    exact (absent _ (P.fit_before false x _ univ) (by rw [same]; exact hp)).elim
  · rfl

theorem range (ok : P.Solution F) {Q : P.Id → P.Term H} (pres : Presents F Q)
    (fresh : Fresh P.univ Q) (t : P.Ty) :
    P.Arg F t ↔ ∃ g, inst (P.extract Q) g ∧ t = P.T g := by
  constructor
  · rintro ⟨_,v,h,rfl,_⟩
    exact argument ok pres h
  · rintro ⟨g,q,rfl⟩
    obtain ⟨v,h,arg,_⟩ := arbitrary_opening ok pres fresh q (fun _ => P.R)
    exact ⟨_,v,h,arg,rfl⟩

end JCA.Programs.Program
