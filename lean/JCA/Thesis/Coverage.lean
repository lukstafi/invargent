import JCA.Thesis.Enumerator

namespace JCA.Thesis
variable {S K X : Type} {F : Signature S K} {E V Y Z : S → Type} {L : Language S}

namespace Equations

variable [DecidableEq X] [DecidableEq K]

/-- Repaired Lemma A.12. Project *after* combining all the type
    equations. The equivalence holds at each fixed side valuation. -/
theorem joint_projection (H : Equations F E X) (ρ : Family E V) (base : Ty F V) (P : Prop) :
    (∃ θ, H.Holds ρ θ ∧ P) ↔ ∃ d, H.solve = some d ∧ d.guard.Holds ρ ∧ P := by
  constructor
  · rintro ⟨θ,h,p⟩
    obtain ⟨d,e,g,_⟩ := (H.solve_exact V ρ θ).mp h
    exact ⟨d,e,g,p⟩
  · rintro ⟨d,e,g,p⟩
    exact ⟨_,(H.solve_exact V ρ _).mpr
      ⟨d,e,g,fun _ => base,fun _ => rfl⟩,p⟩

theorem side_entailment (H : Equations F E X) (base : Ty F V)
    (P C : Family E V → Prop) :
    (∀ ρ θ, H.Holds ρ θ → P ρ → C ρ) ↔
      ∀ ρ d, H.solve = some d → d.guard.Holds ρ → P ρ → C ρ := by
  constructor
  · intro h ρ d solved g p
    obtain ⟨θ,ok,okP⟩ := (H.joint_projection ρ base (P ρ)).mpr ⟨d,solved,g,p⟩
    exact h ρ θ ok okP
  · intro h ρ θ ok p
    obtain ⟨d,solved,g,okP⟩ := (H.joint_projection ρ base (P ρ)).mp ⟨θ,ok,p⟩
    exact h ρ d solved g okP

end Equations

namespace Coverage

/-- Side plug-ins may introduce their own private names. All old names,
    including those shared with the type equations, stay fixed. -/
abbrev Extend (Y Z : S → Type) (s : S) := Y s ⊕ Z s

def embed (H : Equations F (Expr L Y) X) : Equations F (Expr L (Extend Y Z)) X :=
  H.subst (fun _ => Expr.subst (fun y => .var (.inl y))) Term.hole

def fill (M : Model L V) (θ : Family Z (Expr L Y)) (r : Family Y V) :
    Family (Extend Y Z) V :=
  fun s => Sum.elim (r s) (fun z => (θ s z).eval M (r s))

theorem embed_iff {M : Model L V} {θ : Family Z (Expr L Y)}
    {r : Row F V X Y} {H : Equations F (Expr L Y) X} :
    (embed H).Holds (readSide M.read (fill M θ r.side)) r.types ↔
      H.Holds (readSide M.read r.side) r.types := by
  rw [embed,Equations.holds_subst]
  have eq : (fun s e => readSide M.read (fill M θ r.side) s
      (Expr.subst (fun y : Y s => .var (.inl y)) e)) = readSide M.read r.side := by
    funext s e
    exact Expr.eval_subst M _ _ _
  rw [eq]; rfl

variable (M : Model L V) (H : Equations F (Expr L Y) X)
  (old : (s : S) → Pure L Y s) (out : (s : S) → Pure L (Extend Y Z) s)

def Local (s : S) :=
  ∃ θ : Z s → Expr L Y s, ∀ r, (old s).Holds M r →
    (out s).Holds M (Sum.elim r (fun z => (θ z).eval M r))

/-- Term-instantiated coverage of the whole mixed conjunction follows
    from coverage at a rigid interface. The output witness is syntactic
    and fixed *before* quantifying over ordinary rows. -/
theorem glue (each : ∀ s, Local M old out s) :
    ∃ θ : Family Z (Expr L Y), ∀ r : Row F V X Y,
      (H.Holds (readSide M.read r.side) r.types ∧ ∀ s, (old s).Holds M (r.side s)) →
      (embed H).Holds (readSide M.read (fill M θ r.side)) r.types ∧
        ∀ s, (out s).Holds M (fill M θ r.side s) := by
  refine ⟨fun s => (each s).choose,?_⟩
  rintro r ⟨types,side⟩
  exact ⟨(embed_iff (r := r)).mpr types,fun s => (each s).choose_spec _ (side s)⟩

end Coverage
end JCA.Thesis
