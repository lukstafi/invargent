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

theorem range_pair (ok : P.Solution F) {Q : P.Id → P.Term H} (pres : Presents F Q)
    (s t : P.Ty) :
    P.Pair F s t ↔
      ∃ θ, s = P.T (fun x => (P.extract Q x).eval θ) ∧ t = (Q (P.pos .ret)).eval θ := by
  have fit := ((P.solution_iff _).mp ok).2 (.fit false)
  have domain (v) (h : projects F v) : P.Fits false v :=
    (P.fit_iff _ _).mp (fit.2 _ h (P.fit_true _ _))
  constructor
  · rintro ⟨v,h,rfl,rfl⟩
    obtain ⟨θ,e⟩ := (pres v).mp h
    exact ⟨θ,(domain _ h).symm.trans (congrArg P.T (funext fun x => e _)),e _⟩
  · rintro ⟨θ,rfl,rfl⟩
    have h := (pres (fun i => (Q i).eval θ)).mpr ⟨θ,fun _ => rfl⟩
    exact ⟨_,h,(domain _ h).symm,rfl⟩

theorem range (ok : P.Solution F) {Q : P.Id → P.Term H} (pres : Presents F Q)
    (t : P.Ty) :
    P.Arg F t ↔ ∃ g, inst (P.extract Q) g ∧ t = P.T g := by
  constructor
  · rintro ⟨_,v,h,rfl,_⟩
    exact argument ok pres h
  · rintro ⟨g,⟨θ,e⟩,rfl⟩
    exact ⟨_,(range_pair ok pres _ _).mpr ⟨θ,congrArg _ (funext e),rfl⟩⟩

/-- At any pair of input and output types allowed by F, the constructor
    variables can still be set arbitrarily. -/
theorem arbitrary_opening (ok : P.Solution F) {s t : P.Ty} (pair : P.Pair F s t)
    (u : P.Valuation) :
    ∃ v, projects F v ∧ v (P.pos .arg) = s ∧ v (P.pos .ret) = t ∧
      ∀ j, P.univ j → v j = u j := by
  obtain ⟨Q,pres,fresh⟩ := realize ok
  obtain ⟨w,h,rfl,rfl⟩ := pair
  obtain ⟨ρ,instQ⟩ := (pres _).mp h
  let θ := assign P.univ Q ρ u
  let v := fun j => (Q j).eval θ
  have f : projects F v := (pres _).mpr ⟨θ,fun _ => rfl⟩
  have unchanged (x : P.Var) (early : x.block = 0) : v (P.pos x) = w (P.pos x) := by
    rw [instQ]
    apply congr_eval
    intro p hp
    unfold θ assign
    split
    · rename_i found
      obtain ⟨univ,e⟩ := found.choose_spec
      obtain ⟨q,eq,absent⟩ := fresh _ univ
      have same := Pattern.hole.inj (eq.symm.trans e)
      have before : P.pos x < found.choose := by
        have lt : P.pos x < P.pos (P.name found.choose) :=
          P.before (early.symm ▸ Var.input_later univ)
        rwa [pos_name] at lt
      exact (absent _ before (by rw [same]; exact hp)).elim
    · rfl
  exact ⟨v,f,unchanged .arg rfl,unchanged .ret rfl,(legal_assign P.univ Q fresh ρ).1 u⟩

end JCA.Programs.Program
