import JCA.Restricted.Unary

namespace JCA.Restricted.Packed
open Programs Binary.Signature Pattern InvarGenT

noncomputable section
variable {X H : Type} (P : Program arity X)

theorem clause_iff (i : Bool) (g : X → Packed.Ty) (t : Packed.Ty) (Γ : Env) (inv : Invariant) :
    Clause inv false false Γ (pat P i) Fin.elim0 Fin.elim0 (body P i)
      (encode (T (packG P.xs g))) (encode t) ↔
      ∀ b, g = before P i b → t = signature.R ∧ ∃ c, after P i c = b := by
  constructor
  · rintro ⟨_,arm⟩ b eq
    have h := (binds P i _ _).mpr ⟨b,congrArg _ (congrArg _ eq),rfl⟩
    obtain ⟨_,_,_,_,run⟩ := arm _ h (by simp [Facts])
    exact (apply_iff P i b t Γ inv).mp (run (fun j => nomatch j))
  · intro ok
    refine .arm (.inr (.ctor (k := K P i) (packG P.xs g) (fun _ _ _ => .bind _ _))) ?_
    intro Δ binding _
    obtain ⟨b,eq,rfl⟩ := (binds P i _ Δ).mp binding
    rw [T_inj,pack_inj] at eq
    exact .guards Fin.elim0 Fin.elim0 (fun i => nomatch i) (fun i => nomatch i)
      (fun _ => (apply_iff P i b t Γ inv).mpr (ok b eq))

theorem typed_iff (g : X → Packed.Ty) (t : Packed.Ty) (Γ : Env) (inv : Invariant) :
    Typed inv false Γ (expr P) (encode (signature.arrow (T (packG P.xs g)) t)) ↔
      ∀ i b, g = before P i b → t = signature.R ∧ ∃ c, after P i c = b := by
  rw [expr,encode,Core.arrow]
  constructor
  · intro h i
    cases h with
    | abs clauses =>
      cases i
      · exact (clause_iff P false g t Γ inv).mp (clauses 0)
      · exact (clause_iff P true g t Γ inv).mp (clauses 1)
  · intro h
    exact .abs fun j => (clause_iff P (Core.row j) g t Γ inv).mpr (h _)

def Inhabits (Γ : Env) (inv : Invariant) :=
  ∃ (H : Type) (p : Term H), (∀ θ, Typed inv false Γ (expr P) (encode (p.eval θ))) ∧
    ∀ i, ∃ θ s t Δ, p.eval θ = signature.arrow s t ∧ (pat P i).Binds (encode s) Δ

/-- Recover a relation on the old indices even when the source scheme has
    a variable in place of some or all of the packing spine. -/
def extract (p : Term H) : Constraint signature.rank (X ⊕ Option H) :=
  [⟨p.sub (fun y => hole (.inr (some y))),
    Core.function signature
      (signature.tag (fun _ => pack P.xs (fun x => hole (.inl x)))) (hole (.inr none))⟩]

theorem extracted (p : Term H) (g : X → Packed.Ty) :
    projects (extract P p) g ↔
    ∃ θ t, p.eval θ = signature.arrow (T (packG P.xs g)) t := by
  simp only [extract,projects,Holds,List.mem_singleton,forall_eq,eval_sub,Core.eval_function,
    Program.tag_eval,pack_eval,eval,Sum.elim_inl,Sum.elim_inr]
  exact ⟨fun ⟨b,h⟩ => ⟨_,_,h⟩, fun ⟨θ,t,h⟩ => ⟨fun y => y.elim t θ,h⟩⟩

end
end JCA.Restricted.Packed
