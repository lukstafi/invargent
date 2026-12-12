import InvarGenT.Progress.Infinite
import InvarGenT.Progress.Program

namespace InvarGenT.Progress.Machine
open Runtime Outcome
variable {V : Type} (M : Machine V)

/-- A more precise focus for an infinite run. All preceding installations
    and tests have returned. -/
inductive Started (foreign : Name → V) : Store V → List Item → Store V → Expr → Prop where
  | definition {ρ p σ e exports rest} :
      Started foreign ρ (.define p σ e exports :: rest) ρ e
  | test {ρ x σ rhs before e after v rest} :
      Build M.heap (ρ.push x v) rhs v →
      (∀ f ∈ before, M.Returns (ρ.push x v) f) →
      Started foreign ρ (.recursive x σ rhs (before ++ e::after) :: rest) (ρ.push x v) e
  | later {ρ δ i rest η e} : Installed M.heap M.calls foreign ρ i δ →
      Started foreign δ rest η e → Started foreign ρ (i :: rest) η e

variable {M} {ρ : Store V} {foreign : Name → V} {s : Scope} {inv : Invariant} {ext : External}

theorem Started.focus {items δ e} (h : M.Started foreign ρ items δ e) :
    Focus M.heap M.calls foreign ρ items δ e := by
  induction h with
  | definition => exact .definition
  | test built => exact .test built (List.mem_append_right _ (.head _))
  | later done _ ih => exact .later done.1 ih

private theorem prev {α : Type} {a : Outcome α} (h : Refines a .cutoff) : a = .cutoff :=
  h.elim id id

theorem test_loop (mem : M.Storage s) (svc : M.Services .single inv ext)
    {tests : List Expr}
    (known : ∀ e ∈ tests, s.admits e)
    (ok : ∀ e ∈ tests, Ready inv ext M.heap ρ e)
    (stalled : ∀ d, Outcome.all (M.run d ρ) tests = .cutoff) :
    ∃ first e last, tests = first ++ e::last ∧ (∀ f ∈ first, M.Returns ρ f) ∧ M.Running ρ e := by
  induction tests with
  | nil => have h := stalled 0; contradiction
  | cons e tests ih =>
    rcases behavior mem svc (known _ (.head _)) (ok _ (.head _)) with done|miss|path
    · have tail : ∀ d, Outcome.all (M.run d ρ) tests = .cutoff := by
        intro d
        obtain ⟨_,_,n,h⟩ := done
        have cut := stalled (max d n)
        rw [Outcome.all,h _ (Nat.le_max_right ..)] at cut
        have next : Outcome.all (M.run (max d n) ρ) tests = .cutoff := cut
        have large := all_refines tests (M.run_refines (Nat.le_max_left d n) ρ)
        rw [next] at large
        exact prev large
      obtain ⟨first,f,last,eq,before,loop⟩ :=
        ih (fun _ m => known _ (.tail _ m)) (fun _ m => ok _ (.tail _ m)) tail
      refine ⟨e::first,f,last,by rw [eq]; rfl,?_,loop⟩
      intro g m
      exact (List.mem_cons.mp m).elim (fun h => h.symm ▸ done) (before g)
    · obtain ⟨_,n,fail⟩ := miss
      have cut := stalled n
      rw [Outcome.all,fail _ (Nat.le_refl _)] at cut
      contradiction
    · exact ⟨[],e,tests,rfl,by simp,path.running⟩

theorem install_loop (mem : M.Storage s) (svc : M.Services .single inv ext)
    {Γ i} (known : s.item i) (ok : Item.OK inv Γ i)
    (env : Models (Has inv ext M.heap) ρ Γ) {items : List Item}
    (stalled : ∀ d, M.install foreign d ρ i = .cutoff) :
    ∃ δ e, M.Started foreign ρ (i::items) δ e ∧ M.Running δ e := by
  cases ok with
  | prim => have h := stalled 0; contradiction
  | @define p _ rhs _ _ _ _ _ _ =>
    refine ⟨_,_,.definition,fun d => ?_⟩
    have cut := stalled d
    rw [install] at cut
    cases h : M.run d ρ rhs <;> rw [h] at cut <;> try contradiction
    · simp only [bind,thenRun] at cut
      split at cut <;> contradiction
  | @recursive x σ rhs tests safe _ typed checks =>
    let v := M.recursive ρ x rhs
    let δ := ρ.push x v
    have built := mem.recursive ρ x rhs known.2.1 known.1 safe
    have inner : Models (Has inv ext M.heap) δ (Γ.push x σ) :=
      env.push (recursive_allocation env safe built typed)
    have blocked : ∀ d, Outcome.all (M.run d δ) tests = .cutoff := by
      intro d
      have cut := stalled d
      change (Outcome.all (M.run d δ) tests >>= fun _ => .value δ) = .cutoff at cut
      cases h : Outcome.all (M.run d δ) tests <;> rw [h] at cut <;> first | rfl | contradiction
    obtain ⟨first,e,last,eq,prev,loop⟩ := test_loop mem svc known.2.2
      (fun f m => ⟨_,_,_,inner,checks f m⟩) blocked
    subst tests
    exact ⟨_,_,.test built prev,loop⟩

end InvarGenT.Progress.Machine

namespace InvarGenT.Progress.Machine
open Runtime Outcome
variable {V : Type} {M : Machine V} {ρ : Store V} {foreign : Name → V}
    {s : Scope} {inv : Invariant} {ext : External}

theorem load_loop (mem : M.Storage s) (svc : M.Services .single inv ext)
    {Γ items} (known : s.program items) (ok : WellTyped inv Γ items)
    (supplied : ∀ i ∈ items, Supplies inv ext M.heap foreign i)
    (env : Models (Has inv ext M.heap) ρ Γ)
    (stalled : ∀ d, M.load foreign d ρ items = .cutoff) :
    ∃ δ e, M.Started foreign ρ items δ e ∧ M.Running δ e := by
  induction ok generalizing ρ with
  | nil => have h := stalled 0; contradiction
  | @cons Γ i items initial _ ih =>
    by_cases head : ∀ d, M.install foreign d ρ i = .cutoff
    · exact install_loop mem svc (known _ (.head _)) initial env head
    obtain ⟨n,h⟩ := Classical.not_forall.mp head
    have cut := stalled n
    rw [load] at cut
    cases result : M.install foreign n ρ i with
    | cutoff => exact (h result).elim
    | fault | unmatched => rw [result] at cut; contradiction
    | value δ =>
      have done := install_reports (foreign := foreign) mem svc (known _ (.head _)) initial env n items
      rw [result] at done
      have step : Installed M.heap M.calls foreign ρ i δ := done
      have next := step.1.models svc.accurate svc.contract (supplied _ (.head _)) initial env
      have forever (d) : M.load foreign d δ items = .cutoff := by
        have longer := stalled (max d n)
        have eq := (M.install_refines foreign (Nat.le_max_right d n) ρ i).resolve_left h
        rw [load,← eq,result] at longer
        have tail : M.load foreign (max d n) δ items = .cutoff := longer
        have large := M.load_refines foreign (Nat.le_max_left d n) δ items
        rw [tail] at large
        exact prev large
      obtain ⟨_,_,start,loop⟩ := ih (fun _ m => known _ (.tail _ m))
        (fun _ m => supplied _ (.tail _ m)) next forever
      exact ⟨_,_,.later step start,loop⟩

end InvarGenT.Progress.Machine
