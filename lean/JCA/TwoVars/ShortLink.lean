import JCA.TwoVars.Choice
import JCA.TwoVars.Twins
import JCA.TwoRigid.FiveFour

namespace JCA.TwoVars.Short
open Chains TwoRigid

variable {C S : Type} {P : Spec C S} {x y z : Raw C S} {c : C} {s t : S} {i : Bool}

theorem test_unique (h : P.TestTree false x s) (g : P.TestTree i x t) : s = t := by
  induction h generalizing t with
  | input => cases g; rfl
  | literal => cases g; rfl
  | node _ _ ih jh =>
    cases g with
    | node l r => rw [ih l,jh r]

/-- If the right reading is a check literal, it must report the very
    state assigned by the single tester. This includes whole subtrees
    collapsed to a literal by the right congruence. -/
theorem check_state (h : P.TestTree false x s) (g : Linked P x (.leaf (.check i t))) : s = t :=
  test_unique h (Spec.test_shape.mp ((test_link P x i t).mp g))

theorem link_input (g : Linked P (.leaf (.input c)) y) :
    y = .leaf (.input c) ∨ (∃ i, y = .leaf (.check i (P.machine.leaf c))) ∨
      ∃ b, y = dst false (P.view b c) := by
  obtain ⟨w,e,rfl⟩ := g
  rw [read_left] at e
  cases w with
  | leaf a =>
    cases a with
    | input => cases e; exact .inl rfl
    | test i a => cases e; exact .inr (.inl ⟨i,rfl⟩)
    | emit b a => cases e; exact .inr (.inr ⟨b,erase_output b (P.view b c)⟩)
    | _ => cases e
  | fork l r =>
    change Spec.left (P.read false l) (P.read false r) = .leaf (.input c) at e
    unfold Spec.left at e
    split at e
    · split at e <;> cases e
    · contradiction

theorem link_check (g : Linked P (.leaf (.check i s)) y) : y = .leaf (.check i s) := by
  obtain ⟨w,e,rfl⟩ := g
  rw [read_left] at e
  cases w with
  | leaf a =>
    cases a <;> cases e
    rfl
  | fork l r =>
    change Spec.left (P.read false l) (P.read false r) = .leaf (.check i s) at e
    unfold Spec.left at e
    split at e
    · split at e <;> cases e
    · contradiction

theorem link_pair (g : Linked P (.fork x y) z) :
    ∃ l r, Linked P x l ∧ Linked P y r ∧ z = P.right l r := by
  obtain ⟨w,e,rfl⟩ := g
  cases w with
  | leaf a =>
    rw [read_left] at e
    cases a <;> cases e
  | fork l r =>
    rw [read_fork] at e
    obtain ⟨u,v⟩ := Four.left_inv (l := read P false l) (r := read P false r) e
    exact ⟨_,_,⟨l,u,rfl⟩,⟨r,v,rfl⟩,read_fork ..⟩

theorem link_fork {l r : Raw C S} (g : Linked P (.fork x y) (.fork l r)) :
    Linked P x l ∧ Linked P y r := by
  obtain ⟨a,b,f,h,e⟩ := link_pair g
  obtain ⟨rfl,rfl⟩ := Four.right_inv P e.symm
  exact ⟨f,h⟩

/-- A pure output can only come from an actual source, even though
    the single tester alone permits precomputed states. -/
theorem source {u : Data C} (h : P.TestTree false x s) (g : Linked P x (dst false u)) :
    ∃ t, x = src t ∧ P.machine.eval t = s := by
  induction h generalizing u with
  | input c => exact ⟨.leaf c,rfl,rfl⟩
  | literal =>
    have e := link_check g
    cases u <;> cases e
  | node _ _ ih jh =>
    cases u with
    | leaf c =>
      obtain ⟨_,_,_,_,e⟩ := link_pair g
      unfold Spec.right at e
      split at e
      · split at e <;> cases e
      · cases e
    | fork l r =>
      obtain ⟨a,b⟩ := link_fork (l := dst false l) (r := dst false r) g
      obtain ⟨s,rfl,rfl⟩ := ih a
      obtain ⟨t,rfl,rfl⟩ := jh b
      exact ⟨.fork s t,rfl,rfl⟩

end JCA.TwoVars.Short
