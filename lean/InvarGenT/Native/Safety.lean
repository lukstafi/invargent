import InvarGenT.Native.Path

namespace InvarGenT.Native
open Runtime
variable {V : Type} {heap : Heap V} {calls : Calls V} {s : Config}
  {inv : Invariant} {ext : External}

inductive Bad (s : Config) (ext : External) (inv : Invariant) (heap : Heap V) (calls : Calls V) :
    Store V → Expr → Prop where
  | reject {ρ} : Bad s ext inv heap calls ρ .reject
  | assertion {ρ a b e u v m n} :
      Run s heap calls ρ a u → Run s heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → ¬ m ≤ n →
      Bad s ext inv heap calls ρ (.assertLe a b e)
  | primitive {ρ f a fn arg x} :
      Run s heap calls ρ f fn → Run s heap calls ρ a arg → heap fn = .primitive x →
      (¬ ∃ t u, ext x t u ∧ Has inv ext heap arg t) →
      Bad s ext inv heap calls ρ (.app f a)

/-- Only the operands must have returned. In particular a missing heap
    address for the wrapped result cannot hide an overflow. -/
inductive Overflow (s : Config) (heap : Heap V) (calls : Calls V) : Store V → Expr → Prop where
  | add {ρ a b u v m n} :
      Run s heap calls ρ a u → Run s heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → ¬ Fits s.w (m+n) →
      Overflow s heap calls ρ (.add a b)
  | scale {ρ a u k m} :
      Run s heap calls ρ a u → heap u = .integer m → ¬ Fits s.w (k*m) →
      Overflow s heap calls ρ (.scale k a)

theorem call_domain {ρ f a fn arg x}
    (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (ready : Ready inv ext (s.view heap) ρ (s.shadow (.app f a)))
    (ef : Run s heap calls ρ f fn) (ea : Run s heap calls ρ a arg)
    (h : heap fn = .primitive x) : ∃ t u, ext x t u ∧ Has inv ext heap arg t := by
  obtain ⟨_,_,_,env,typed⟩ := ready
  cases typed with
  | app hf ha =>
    have vf := (ef.preserves accurate prims env hf).2
    have va := (ea.preserves accurate prims env ha).2
    exact ⟨_,_,vf.primitive (s.primitive h), Config.value_erase va⟩

theorem no_failure {ρ e} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (ready : Ready inv ext (s.view heap) ρ (s.shadow e)) :
    ¬ Bad s ext inv heap calls ρ e := by
  intro fail
  cases fail with
  | reject =>
    obtain ⟨_,_,_,_,typed⟩ := ready
    cases typed
  | assertion el er hl hr bad =>
    obtain ⟨_,_,_,env,typed⟩ := ready
    cases typed with
    | assertLe l r le _ =>
      rw [(el.preserves accurate prims env l).2.read (s.integer hl),
        (er.preserves accurate prims env r).2.read (s.integer hr)] at bad
      exact bad le
  | primitive ef ea h bad => exact bad (call_domain accurate prims ready ef ea h)

theorem no_overflow {ρ e} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (ready : Ready inv ext (s.view heap) ρ (s.shadow e)) (checks : s.static = true) :
    ¬ Overflow s heap calls ρ e := by
  obtain ⟨_,_,_,env,typed⟩ := ready
  intro fail
  cases fail with
  | add el er hl hr bad =>
    obtain ⟨_,_,_,bound,l,r⟩ := Config.add_iff.mp typed
    rw [(el.preserves accurate prims env l).2.read (s.integer hl),
      (er.preserves accurate prims env r).2.read (s.integer hr)] at bad
    exact bad (bound checks)
  | scale el hl bad =>
    obtain ⟨_,_,bound,l⟩ := Config.scale_iff.mp typed
    rw [(el.preserves accurate prims env l).2.read (s.integer hl)] at bad
    exact bad (bound checks)

theorem safety {ρ e δ f} (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    (start : Ready inv ext (s.view heap) ρ (s.shadow e)) (path : Path s heap calls ρ e δ f) :
    Reaches heap calls ρ e δ f ∧ ¬ Bad s ext inv heap calls δ f ∧
      (s.static = true → ¬ Overflow s heap calls δ f) := by
  obtain ⟨replay,ready⟩ := path.replay accurate prims start
  exact ⟨replay, no_failure accurate prims ready, no_overflow accurate prims ready⟩

end InvarGenT.Native
