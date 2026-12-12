import JCA.TwoRigid.Base

namespace JCA.TwoRigid.Spec
open Chains

variable {C S : Type} (P : Spec C S)

/-- The right reading of a link is a test state only if the left
    tree has input leaves or test literals of the requested colour. -/
inductive TestTree (i : Bool) : Raw C S → S → Prop where
  | input (c : C) : TestTree i (.leaf (.input c)) (P.machine.leaf c)
  | literal (s : S) : TestTree i (.leaf (.check i s)) s
  | node {x y s t} : TestTree i x s → TestTree i y t →
    TestTree i (.fork x y) (P.machine.fork s t)

/-- In the other direction the left reading can collapse to a fixed
    ok-symbol. Only matching literals of that colour can then occur
    beside the intended output symbols. -/
inductive PlainTree (b i : Bool) : Raw C S → Prop where
  | output (c : C) : PlainTree b i (.leaf (.output b c))
  | literal : PlainTree b i (.leaf (.ok b i))
  | node {x y} : PlainTree b i x → PlainTree b i y → PlainTree b i (.fork x y)

variable {P} {x y : Raw C S} {b i : Bool} {s : S}

theorem test_fork (h : P.right x y = .leaf (.check i s)) :
    ∃ u v, x = .leaf (.check i u) ∧ y = .leaf (.check i v) ∧ P.machine.fork u v = s := by
  unfold right at h
  split at h
  · split at h
    · rename_i eq
      cases eq
      cases h
      exact ⟨_,_,rfl,rfl,rfl⟩
    · contradiction
  · contradiction

theorem plain_fork (h : left x y = .leaf (.ok b i)) :
    x = .leaf (.ok b i) ∧ y = .leaf (.ok b i) := by
  unfold left at h
  split at h
  · split at h
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      cases h
      exact ⟨rfl,rfl⟩
    · contradiction
  · contradiction

theorem TestTree.free (h : P.TestTree i x s) (y : Raw C S) : left x y = .fork x y := by
  cases h <;> rfl

theorem PlainTree.free (h : PlainTree b i x) (P : Spec C S) (y : Raw C S) :
    P.right x y = .fork x y := by
  cases h <;> rfl

theorem test_leaf (a : Symbol C S) (h : P.atom true a = .leaf (.check i s)) :
    P.TestTree i (P.atom false a) s := by
  cases a with
  | emit b c =>
    simp only [atom,if_true] at h
    cases e : P.view b c <;> rw [e] at h <;> cases h
  | test j c =>
    cases h
    exact .input _
  | check j t =>
    cases h
    exact .literal _
  | _ => cases h

theorem plain_leaf (a : Symbol C S) (h : P.atom false a = .leaf (.ok b i)) :
    PlainTree b i (P.atom true a) := by
  cases a with
  | plain k j c =>
    cases h
    exact .output _
  | ok k j =>
    cases h
    exact .literal
  | _ => cases h

theorem test_read (r : Raw C S) (h : P.read true r = .leaf (.check i s)) :
    P.TestTree i (P.read false r) s := by
  induction r generalizing s with
  | leaf a => exact test_leaf _ h
  | fork l r ih jh =>
    obtain ⟨u,v,left',right',rfl⟩ := test_fork (P := P) (x := P.read true l)
      (y := P.read true r) h
    have a := ih left'
    rw [read,join,if_neg (by decide),(a.free _)]
    exact .node a (jh right')

theorem plain_read (r : Raw C S) (h : P.read false r = .leaf (.ok b i)) :
    PlainTree b i (P.read true r) := by
  induction r with
  | leaf a => exact plain_leaf _ h
  | fork l r ih jh =>
    obtain ⟨left',right'⟩ := plain_fork (x := P.read false l) (y := P.read false r) h
    have a := ih left'
    rw [read,join,if_pos rfl,a.free]
    exact .node a (jh right')

theorem test_shape : P.Linked x (.leaf (.check i s)) ↔ P.TestTree i x s := by
  refine ⟨fun ⟨r,e,h⟩ => e ▸ test_read r h,?_⟩
  intro h
  induction h with
  | input c => exact ⟨.leaf (.test i c),rfl,rfl⟩
  | literal v => exact ⟨.leaf (.check i v),rfl,rfl⟩
  | node a _ ih jh =>
    obtain ⟨l,x,u⟩ := ih
    obtain ⟨r,y,v⟩ := jh
    refine ⟨.fork l r,?_,?_⟩
    · rw [read,x,y,join,if_neg (by decide),a.free]
    · simp [read,u,v,join,right]

theorem plain_shape : P.Linked (.leaf (.ok b i)) y ↔ PlainTree b i y := by
  refine ⟨fun ⟨r,h,e⟩ => e ▸ plain_read r h,?_⟩
  intro h
  induction h with
  | output c => exact ⟨.leaf (.plain b i c),rfl,rfl⟩
  | literal => exact ⟨.leaf (.ok b i),rfl,rfl⟩
  | node a _ ih jh =>
    obtain ⟨l,x,u⟩ := ih
    obtain ⟨r,y,v⟩ := jh
    refine ⟨.fork l r,?_,?_⟩
    · simp [read,x,y,join,left]
    · rw [read,u,v,join,if_pos rfl,a.free]

end JCA.TwoRigid.Spec
