import JCA.TwoRigid.TwinShape

namespace JCA.TwoRigid.Spec
open Chains

variable {C S : Type} (P : Spec C S)

/-- Even if the tester states are initially different, the presence
    of both colours forces a pure source and uniquely determines the
    two states. No reachability hypothesis on states is needed. -/
theorem test_intersection {x : Raw C S} {s t : S}
    (a : P.TestTree false x s) (b : P.TestTree true x t) :
    ∃ u : Data C, x = src u ∧ P.machine.eval u = s ∧ s = t := by
  induction a generalizing t with
  | input c =>
    cases b
    exact ⟨.leaf c,rfl,rfl,rfl⟩
  | literal => cases b
  | node _ _ ih jh =>
    cases b with
    | node l r =>
      obtain ⟨u,rfl,rfl,rfl⟩ := ih l
      obtain ⟨v,rfl,rfl,rfl⟩ := jh r
      exact ⟨.fork u v,rfl,rfl,rfl⟩

theorem plain_intersection {y : Raw C S} {b : Bool}
    (l : PlainTree b false y) (r : PlainTree b true y) :
    ∃ t : Data C, y = dst b t := by
  induction l with
  | output c => exact ⟨.leaf c,rfl⟩
  | literal => cases r
  | node _ _ ih jh =>
    cases r with
    | node a d =>
      obtain ⟨u,rfl⟩ := ih a
      obtain ⟨v,rfl⟩ := jh d
      exact ⟨.fork u v,rfl⟩

theorem test_src (t : Data C) (i : Bool) :
    P.TestTree i (src t) (P.machine.eval t) := by
  induction t with
  | leaf c => exact .input c
  | fork _ _ ih jh => exact .node ih jh

theorem plain_dst (t : Data C) (b i : Bool) : PlainTree (S := S) b i (dst b t) := by
  induction t with
  | leaf c => exact .output c
  | fork _ _ ih jh => exact .node ih jh

/-- Testing both copies blocks a witness that inserts a precomputed
    state as a literal leaf. The two links can use unrelated witnesses. -/
theorem test_iff (x : Raw C S) (s : S) :
    (∀ i, P.Linked x (.leaf (.check i s))) ↔ ∃ t : Data C, x = src t ∧ P.machine.eval t = s := by
  constructor
  · intro h
    obtain ⟨t,e,v,_⟩ := P.test_intersection (test_shape.mp (h false)) (test_shape.mp (h true))
    exact ⟨t,e,v⟩
  · rintro ⟨t,rfl,rfl⟩ i
    exact test_shape.mpr (P.test_src t i)

/-- Matching two ok-symbols pins the opposite coordinate to the
    output alphabet of the requested branch. -/
theorem plain_iff (b : Bool) (y : Raw C S) :
    (∀ i, P.Linked (.leaf (.ok b i)) y) ↔ ∃ t : Data C, y = dst b t := by
  constructor
  · exact fun h => plain_intersection (plain_shape.mp (h false)) (plain_shape.mp (h true))
  · rintro ⟨t,rfl⟩ i
    exact plain_shape.mpr (plain_dst t b i)

end JCA.TwoRigid.Spec
