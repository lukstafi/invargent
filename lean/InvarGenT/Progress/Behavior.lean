import InvarGenT.Progress.RunningLoad
import InvarGenT.Progress.Total

namespace InvarGenT.Progress.Machine
open Runtime Outcome

variable {V : Type} (M : Machine V)

def Completes (foreign : Name → V) (inv : Invariant) (ext : External)
    (Γ : Env) (ρ : Store V) (items : List Item) :=
  ∃ δ, Final M foreign inv ext Γ ρ items δ ∧ ∃ n, ∀ d ≥ n, M.load foreign d ρ items = .value δ

def PartialMatch (foreign : Name → V) (ρ : Store V) (items : List Item) :=
  Uncovered M.heap M.calls foreign ρ items ∧ ∃ n, ∀ d ≥ n, M.load foreign d ρ items = .unmatched

def Diverges (foreign : Name → V) (ρ : Store V) (items : List Item) :=
  (∀ d, M.load foreign d ρ items = .cutoff) ∧
    ∃ δ e, M.Started foreign ρ items δ e ∧ M.Infinite δ e

variable {M} {ρ : Store V} {foreign : Name → V}
    {s : Scope} {inv : Invariant} {ext : External}

/-- No fuel premise. The eventual outcome is a typed environment, an
    uncovered match, or one particular definition or test with a single
    infinite chain of visits. -/
theorem classification (mem : M.Storage s) (svc : M.Services .single inv ext)
    {Γ items} (known : s.program items) (ok : WellTyped inv Γ items)
    (supplied : ∀ i ∈ items, Supplies inv ext M.heap foreign i)
    (env : Models (Has inv ext M.heap) ρ Γ) :
    M.Completes foreign inv ext Γ ρ items ∨ M.PartialMatch foreign ρ items ∨
      M.Diverges foreign ρ items := by
  by_cases stalled : ∀ d, M.load foreign d ρ items = .cutoff
  · obtain ⟨δ,e,start,loop⟩ := load_loop mem svc known ok supplied env stalled
    have ready := start.focus.ready svc.accurate svc.contract supplied ok env
    exact .inr (.inr ⟨stalled,δ,e,start,infinite mem svc (Scope.focus known start.focus) ready loop⟩)
  obtain ⟨n,h⟩ := Classical.not_forall.mp stalled
  have later := fun d le => ((M.load_refines foreign (k := d) le ρ items).resolve_left h).symm
  have report := load_reports mem svc known ok supplied env n
  cases eq : M.load foreign n ρ items <;> rw [eq] at report later
  · exact .inl ⟨_,report,n,later⟩
  · exact (h eq).elim
  · exact .inr (.inl ⟨report,n,later⟩)
  · exact False.elim report

theorem total_behavior (mem : M.Storage s) (svc : M.Services .single inv ext)
    {P : Coverage} (valid : P.Valid (Has inv ext M.heap) M.heap)
    {Γ items} (known : s.program items) (ok : WellTyped inv Γ items)
    (supplied : ∀ i ∈ items, Supplies inv ext M.heap foreign i)
    (env : Models (Has inv ext M.heap) ρ Γ) (total : P.program items) :
    M.Completes foreign inv ext Γ ρ items ∨ M.Diverges foreign ρ items := by
  rcases classification mem svc known ok supplied env with done|miss|path
  · exact .inl done
  · exact (Coverage.no_uncovered valid svc.accurate svc.contract env ok total supplied miss.1).elim
  · exact .inr path

end InvarGenT.Progress.Machine
