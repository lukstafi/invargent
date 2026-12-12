import InvarGenT.Progress.Loader

namespace InvarGenT.Progress
open Runtime Outcome
variable {V : Type} {M : Machine V} {s : Scope} {mode : Mode}
    {inv : Invariant} {ext : External} {foreign : Name → V}

theorem boolean {heap : Heap V} {v : V} (h : HasAt mode inv ext heap v .bool) :
    ∃ b, heap v = .boolean b := by
  have frame := h.observe
  generalize heap v = node at frame ⊢
  generalize ht : Ty.bool = t at frame
  cases frame with
  | boolean b => exact ⟨b,rfl⟩
  | @block k _ a _ _ _ =>
    obtain ⟨_,_,_,bad⟩ := k.datatype a
    rw [bad] at ht
    contradiction
  | _ => contradiction

namespace Machine

theorem install_reports (mem : M.Storage s) (svc : M.Services .single inv ext)
    {ρ Γ i} (known : s.item i) (ok : Item.OK inv Γ i)
    (env : Models (Has inv ext M.heap) ρ Γ)
    (d : Nat) (items : List Item) :
    Reports (Installed M.heap M.calls foreign ρ i)
      (Pending M.heap M.calls foreign d ρ (i::items))
      (Uncovered M.heap M.calls foreign ρ (i::items))
      (M.install foreign d ρ i) := by
  cases ok with
  | prim => exact ⟨.prim,trivial⟩
  | @define p σ rhs names _ sat _ typed _ =>
    obtain ⟨_,h⟩ := sat
    let start := run_sound mem svc d known.2 ⟨_,_,_,env,typed _ h⟩
    have seek : Focus M.heap M.calls foreign ρ (.define p σ rhs names :: items) ρ rhs :=
      .definition
    have step := Outcome.Reports.map start (fun _ => id (α := Eval M.heap M.calls ρ rhs _))
      (fun path => show Pending _ _ _ d _ _ from ⟨_,_,seek,path⟩) (Uncovered.inside seek)
    rw [install]
    apply step.bind
    intro v eval
    cases hit : M.probe p v with
    | none => exact Uncovered.export eval ((misses mem known.1).mp hit)
    | some vs => exact ⟨.define eval ((probe_iff mem known.1).mp hit),trivial⟩
  | @recursive x σ rhs tests safe _ typed checks =>
    let v := M.recursive ρ x rhs
    let δ := ρ.push x v
    have built := mem.recursive ρ x rhs known.2.1 known.1 safe
    have inner : Models (Has inv ext M.heap) δ (Γ.push x σ) :=
      env.push (recursive_allocation env safe built typed)
    have test (e) (m : e ∈ tests) :
        Reports (fun w => Eval M.heap M.calls δ e w ∧ ∃ b, M.heap w = .boolean b)
          (Pending M.heap M.calls foreign d ρ (.recursive x σ rhs tests :: items))
          (Uncovered M.heap M.calls foreign ρ (.recursive x σ rhs tests :: items))
          (M.run d δ e) := by
      have seek : Focus M.heap M.calls foreign ρ (.recursive x σ rhs tests :: items) δ e :=
        .test built m
      apply Outcome.Reports.map (run_sound mem svc d (known.2.2 e m) ⟨_,_,_,inner,checks e m⟩)
      · exact fun _ ev => ⟨ev,boolean (ev.preserves svc.accurate svc.contract inner (checks e m))⟩
      · exact fun dep => ⟨_,_,seek,dep⟩
      · exact Uncovered.inside seek
    rw [install]
    apply (all_reports (run := M.run d δ) test).bind
    exact fun _ done => ⟨.recursive built,done⟩

end Machine
end InvarGenT.Progress
