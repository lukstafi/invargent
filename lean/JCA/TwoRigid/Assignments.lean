import JCA.TwoRigid.Pack
import JCA.TwoRigid.Interface
import JCA.TwoRigid.Images
import JCA.TwoRigid.Twins

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

namespace Spec
variable (P : Spec C S) (x : Data C)

theorem test_link (d : Name → Raw C S) (h : P.Conditions x d) (i : Bool) :
    P.Linked (P.read false (d (.check false))) (.leaf (.check i P.accept)) :=
  ⟨d (.check i),h false (.check i),h true (.check i)⟩

theorem tail_link (d : Name → Raw C S) (h : P.Conditions x d) (b i : Bool) :
    P.Linked (.leaf (.ok b i)) (P.read true (d (.tail b false))) :=
  ⟨d (.tail b i),h false (.tail b i),h true (.tail b i)⟩

theorem read_shape (d : Name → Raw C S) (b : Bool) (u : Data C)
    (eq : P.read true (d (.tail b false)) = dst b u) :
    P.read true (value d (P.rhs x true (.emit b))) = dst b (shape x b u) := by
  cases b with
  | false =>
    change P.read true (.fork (.fork (value d (TreeTest.literal (dst false x)))
      (d (.tail false false))) (d (.tail false false))) = _
    rw [TreeTest.value_literal,read,read,read_dst,eq]
    cases x <;> rfl
  | true =>
    change P.read true (.fork (d (.tail true false)) (d (.tail true false))) = _
    rw [read,eq]
    cases u <;> rfl

theorem extract (d : Name → Raw C S) (h : P.Conditions x d) : P.Fits x := by
  obtain ⟨t,hx,accepted⟩ := (P.test_iff _ _).mp (P.test_link x d h)
  refine ⟨t,accepted,fun b => ?_⟩
  obtain ⟨u,hu⟩ := (P.plain_iff b _).mp (P.tail_link x d h b)
  refine ⟨u,(P.emit_iff ..).mp ⟨d (.emit b),?_,?_⟩⟩
  · exact (h false (.emit b)).trans hx
  · exact (h true (.emit b)).trans (P.read_shape x d b u hu)

theorem build (h : P.Fits x) : ∃ d, P.Conditions x d := by
  obtain ⟨t,a,h⟩ := h
  obtain ⟨u,k⟩ := Classical.skolem.mp h
  obtain ⟨c,hc⟩ := Classical.skolem.mp ((P.test_iff (src t) _).mpr ⟨t,rfl,a⟩)
  obtain ⟨v,hv⟩ := Classical.skolem.mp (fun b =>
    Classical.skolem.mp ((P.plain_iff b (dst b (u b))).mpr ⟨_,rfl⟩))
  let d : Name → Raw C S
    | .check i => c i
    | .emit b => inject (.emit b) t
    | .tail b i => v b i
  refine ⟨d,?_⟩
  intro side n
  cases n with
  | check i =>
    cases side
    · exact (hc i).1.trans (hc false).1.symm
    · exact (hc i).2
  | emit b =>
    cases side
    · exact (P.read_emit b t).1.trans (hc false).1.symm
    · rw [P.read_shape x d b (u b) (hv b false).2,← k b]
      exact (P.read_emit b t).2
  | tail b i =>
    cases side
    · exact (hv b i).1
    · exact (hv b i).2.trans (hv b false).2.symm

theorem assignments : (∃ d, P.Conditions x d) ↔ P.Fits x :=
  ⟨fun ⟨d,h⟩ => P.extract x d h,P.build x⟩

end Spec

end JCA.TwoRigid
