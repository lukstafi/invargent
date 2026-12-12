import InvarGenT.Progress.Complete

namespace InvarGenT.Progress
open Runtime Inventory

theorem built_shape {V : Type} {heap : Heap V} {ρ e v}
    (built : Build heap ρ e v) : Structural e := by
  induction built with
  | var | lit | closure => trivial
  | block _ _ ih => exact ih

theorem noted {t : Table} {e} (all : ∀ x ∈ expr e, known t.scope x) :
    t.noted e := by
  induction e with
  | abs =>
    rw [expr,List.forall_mem_cons] at all
    exact all.1
  | ctor k fields ih =>
    rw [expr,List.forall_mem_cons,each_iff] at all
    exact ⟨all.1,fun i => ih i (all.2 i)⟩
  | _ => trivial

/-- The shape restriction is exactly the allocation syntax of Build.
    This concerns the outer allocation. Subterms inside closures still
    need their own checks when the body executes. -/
theorem build_iff {e x} (safe : e.RecValue (some x)) :
    Structural e ↔ ∃ t : Table, ∀ ρ : Store Address, ∃ v, Build t.heap (ρ.push x v) e v := by
  constructor
  · intro h
    obtain ⟨idx,num⟩ := numbering (expr e)
    let t := table (expr e) idx
    exact ⟨t,fun ρ => ⟨_,t.allocated ρ x e (noted num.supports) h safe⟩⟩
  · rintro ⟨t,all⟩
    obtain ⟨_,built⟩ := all blank
    exact built_shape built

end InvarGenT.Progress
