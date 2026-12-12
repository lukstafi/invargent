import InvarGenT.Native.Execution

namespace InvarGenT.Native
open Runtime

variable {V : Type} {heap : Heap V} {calls : Calls V} {s : Config}
  {ext : External} {inv : Invariant}

/-- Prove both claims together. A guard uses the type of each operand
    to select an arm. A successful body in that arm can itself be the
    operand of an arithmetic operation. -/
theorem Run.preserves (accurate : Accurate inv ext (s.view heap))
    (prims : Contract inv ext (s.view heap) calls)
    {ρ e v c Γ t} (run : Run s heap calls ρ e v)
    (env : Models (Has inv ext (s.view heap)) ρ Γ)
    (typed : Typed inv c Γ (s.shadow e) t) :
    Run ⟨s.w,false⟩ heap calls ρ e v ∧ Has inv ext (s.view heap) v t := by
  induction run generalizing Γ c t with
  | var x =>
    cases typed with
    | var h => exact ⟨.var _, env _ _ h⟩
  | lit h =>
    cases typed
    exact ⟨.lit h, Has.close (by rw [s.integer h]; exact .integer _)⟩
  | add _ _ l r ok h il ir =>
    obtain ⟨_,_,rfl,bounds,hl,hr⟩ := Config.add_iff.mp typed
    obtain ⟨el,vl⟩ := il env hl
    obtain ⟨er,vr⟩ := ir env hr
    cases vl.read (s.integer l)
    cases vr.read (s.integer r)
    have fit := ok.elim bounds id
    refine ⟨.add el er l r (Or.inr fit) h, Has.close ?_⟩
    rw [s.integer h, wrap_iff.mpr fit]
    exact .integer _
  | scale _ m ok h ih =>
    obtain ⟨_,rfl,bounds,hm⟩ := Config.scale_iff.mp typed
    obtain ⟨e,v⟩ := ih env hm
    cases v.read (s.integer m)
    have fit := ok.elim bounds id
    refine ⟨.scale e m (Or.inr fit) h, Has.close ?_⟩
    rw [s.integer h, wrap_iff.mpr fit]
    exact .integer _
  | block _ h ih =>
    cases typed with
    | ctor a b guard fields =>
      refine ⟨.block (fun i => (ih i env (fields i)).1) h, Has.close ?_⟩
      rw [s.block h]
      exact .block a b guard fun i => (ih i env (fields i)).2
  | closure h =>
    cases typed with
    | abs arms =>
      refine ⟨.closure h, Has.close ?_⟩
      rw [s.closure h]
      exact .closure env (.abs arms)
  | call _ _ h step fi ai =>
    cases typed with
    | app f a =>
      obtain ⟨ef,vf⟩ := fi env f
      obtain ⟨ea,va⟩ := ai env a
      exact ⟨.call ef ea h step, prims _ _ _ _ _ (vf.primitive (s.primitive h)) va step⟩
  | apply i _ _ eq matched _ _ guards _ fi ai il ir body =>
    cases typed with
    | app f a =>
      obtain ⟨ef,vf⟩ := fi env f
      obtain ⟨ea,va⟩ := ai env a
      obtain ⟨_,_,inner,guarded⟩ :=
        vf.enter va accurate (s.closure eq) (s.matched matched)
      cases guarded with
      | guards _ _ l r go =>
        have pass := go (by
          intro j
          obtain ⟨hl,hr,le⟩ := guards j
          rw [(il j inner (l j)).2.read (s.integer hl), (ir j inner (r j)).2.read (s.integer hr)] at le
          exact le)
        obtain ⟨eb,vb⟩ := body inner pass
        exact ⟨.apply i ef ea eq matched (fun j => (il j inner (l j)).1)
          (fun j => (ir j inner (r j)).1) guards eb,vb⟩
  | assertLe _ _ h k le _ l r b =>
    cases typed with
    | assertLe hl hr _ hb =>
      obtain ⟨eb,vb⟩ := b env hb
      exact ⟨.assertLe (l env hl).1 (r env hr).1 h k le eb,vb⟩
  | assertEq _ _ _ l r b =>
    cases typed with
    | assertEq hl hr hb =>
      obtain ⟨eb,vb⟩ := b env hb
      exact ⟨.assertEq (l env hl).1 (r env hr).1 eb,vb⟩
  | letIn _ matched _ ir ie =>
    cases typed with
    | letIn hr arm =>
      obtain ⟨er,vr⟩ := ir env hr
      obtain ⟨_, inner, he⟩ := (s.matched matched).opening vr accurate env arm
      obtain ⟨eb,vb⟩ := ie inner he
      exact ⟨.letIn er matched eb,vb⟩
  | letRec built _ ih =>
    cases typed with
    | letRec safe defn _ he =>
      obtain ⟨eb,vb⟩ := ih (env.push (recursive_allocation env safe (s.build built) defn)) he
      exact ⟨.letRec built eb,vb⟩

end InvarGenT.Native
