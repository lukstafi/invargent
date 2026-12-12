import JCA.RationalTransfer.Observed
import JCA.RationalTransfer.Trace

namespace JCA.RationalTransfer
open Binary Binary.Problem RationalTrees RationalReplay

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] (E : R.Index)

/-- Read the common finite bodies from the two rational observations. -/
theorem to_trace (h : Witness E) : ∃ P, Trace E.plan P := by
  obtain ⟨v,w,lv,lw,l,r,gen⟩ := h
  obtain ⟨u,one,rfl⟩ := read_view v lv
  obtain ⟨z,two,rfl⟩ := read_view w lw
  simp only [ports_view] at gen
  have body (x : Coord H I) :=
    reify_original _ _ (values_one E false one) (values_one E true two)
      (one x) (two x) (gen x)
  obtain ⟨p,hp⟩ := Classical.skolem.mp body
  let P : R.Tuple R.Slot := ⟨p,fun s => .hole s⟩
  refine ⟨P,fun _ => rfl,⟨fun x => (hp x).1,fun _ => trivial⟩,?_⟩
  have use (b : Bool) (v : Coord H I → Raw) (single : ∀ x, One (v x))
      (check : RationalReplay.Row (pin E b) (conclusion E b) (view v))
      (read : ∀ x, (p x).sub (values E b v) = v x) :
      ∃ θ, (∀ s, One (θ s)) ∧ E.plan.premise b (P.subst θ) ∧
        Binary.Problem.conclusion b (P.subst θ) := by
    have eq : P.subst (values E b v) = ⟨v,values E b v⟩ := by
      change Tuple.mk (fun x => (p x).sub (values E b v)) (values E b v) = _
      rw [funext read]
    refine ⟨_,values_one E b single,?_⟩
    rw [eq]
    exact ⟨fun _ => rfl,(observed E b single).mp check⟩
  intro b
  cases b
  · exact use _ _ one l (fun x => (hp x).2.1)
  · exact use _ _ two r (fun x => (hp x).2.2)

theorem from_trace {P : R.Tuple R.Slot} (h : Trace E.plan P) : Witness E := by
  have use (b : Bool) : ∃ v : Coord H I → Raw, (∀ x, One (v x)) ∧
      RationalReplay.Row (pin E b) (conclusion E b) (view v) ∧
      ∀ x, (P.coord x).sub (values E b v) = v x := by
    obtain ⟨θ,ok,pre,post⟩ := h.observed b
    let v := (P.subst θ).coord
    have single (x) : One (v x) := one_sub (h.single.1 x) (fun s _ => ok s)
    have eq : values E b v = θ := by
      funext s
      have e := pre s
      change (P.slot s).sub θ = _ at e
      rw [h.slots,BinaryJCA.Tree.sub] at e
      exact e.symm
    refine ⟨v,single,(observed E b single).mpr post,?_⟩
    rw [eq]
    exact fun _ => rfl
  obtain ⟨v,_,left,a⟩ := use false
  obtain ⟨w,_,right,b⟩ := use true
  refine ⟨view v,view w,fun _ => old_lift _,fun _ => old_lift _,left,right,?_⟩
  intro x
  rw [ports_view,ports_view]
  change GeneratedF _ _ (lift (v x)) (lift (w x))
  rw [← a x,← b x]
  exact generate_original _ _ _ (h.single.1 x)

/-- Finite observations produced by the monitor suffice for exactly
    the original rigid systems with a common finite solution. -/
theorem transfer (base : Ground L) : Witness E ↔ ∃ env, R.Solves env := by
  rw [← trace_iff E.plan base]
  exact ⟨to_trace E,fun ⟨_,h⟩ => from_trace E h⟩

theorem finite_answer (base : Ground L) : Witness E ↔ HasAnswer E.D E.C :=
  (transfer E base).trans (E.reduction base).symm

end JCA.RationalTransfer
