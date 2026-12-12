import JCA.TwoRigid.Base

namespace JCA.TwoRigid
open Chains
variable {C S : Type}

namespace Spec
variable (P : Spec C S)

/-- A tree accepted by a finite-state test. Its two leaf-substitution
    images must have these particular repeated subtrees. -/
def shape (x : Data C) (b : Bool) (u : Data C) : Data C :=
  .fork (if b then u else .fork x u) u

def Fits (x : Data C) :=
  ∃ t, P.machine.eval t = P.accept ∧ ∀ b, ∃ u, P.project b t = shape x b u

def Sync (x : Data C) :=
  ∃ a : Raw C S, (∀ i, P.Linked a (.leaf (.check i P.accept))) ∧
    ∀ b, ∃ u, (∀ i, P.Linked (.leaf (.ok b i)) u) ∧
      P.Linked a (.fork (if b then u else .fork (dst b x) u) u)

theorem sync_iff
    (test : ∀ (a : Raw C S) (s : S), (∀ i, P.Linked a (.leaf (.check i s))) ↔
      ∃ t, a = src t ∧ P.machine.eval t = s)
    (plain : ∀ (b : Bool) (y : Raw C S), (∀ i, P.Linked (.leaf (.ok b i)) y) ↔
      ∃ t, y = dst b t)
    (emit : ∀ (b : Bool) (x y : Data C), P.Linked (src x) (dst b y) ↔ P.project b x = y)
    (x : Data C) : P.Sync x ↔ P.Fits x := by
  constructor
  · rintro ⟨a,h,k⟩
    obtain ⟨t,rfl,m⟩ := (test a _).mp h
    refine ⟨t,m,fun b => ?_⟩
    obtain ⟨u,l,r⟩ := k b
    obtain ⟨d,rfl⟩ := (plain b u).mp l
    exact ⟨d,(emit b _ _).mp (by cases b <;> exact r)⟩
  · rintro ⟨t,h,k⟩
    refine ⟨src t,(test ..).mpr ⟨t,rfl,h⟩,fun b => ?_⟩
    obtain ⟨u,e⟩ := k b
    have r := (emit b _ _).mpr e
    exact ⟨dst b u,(plain ..).mpr ⟨u,rfl⟩,by cases b <;> exact r⟩

end Spec

end JCA.TwoRigid
