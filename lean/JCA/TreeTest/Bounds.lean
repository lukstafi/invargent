import JCA.TreeTest.Bundle
import JCA.TreeTest.Sharing

/- The target of a successful state test is one of the shared witnesses.
   An unreachable state needs just one extra fork above the input. -/
namespace JCA.TreeTest.Machine
open Chains

variable {C S X A : Type}

private theorem closed_literal {xs : List (Data C)} (h : ClosedList xs) :
    ClosedList (xs.map (literal (X := X))) := by
  intro l r mem
  obtain ⟨t,ht,he⟩ := List.mem_map.mp mem
  cases t with
  | leaf => contradiction
  | fork u v =>
    obtain ⟨hl,hr⟩ := Data.fork.inj he
    exact ⟨List.mem_map.mpr ⟨u,(h u v ht).1,hl⟩,List.mem_map.mpr ⟨v,(h u v ht).2,hr⟩⟩

private theorem closed_dup (t : Data A) : ClosedList (.fork t t :: subterms t) := by
  intro l r mem
  rcases List.mem_cons.mp mem with eq|h
  · cases eq
    exact ⟨.tail _ (subterms_mem _),.tail _ (subterms_mem _)⟩
  · exact (closed_subterms t l r h).imp (.tail _) (.tail _)

private theorem closed_append {xs ys : List (Data A)} (hx : ClosedList xs) (hy : ClosedList ys) :
    ClosedList (xs ++ ys) := by
  intro l r mem
  rcases List.mem_append.mp mem with h|h
  · exact (hx l r h).imp (List.mem_append_left _) (List.mem_append_left _)
  · exact (hy l r h).imp (List.mem_append_right _) (List.mem_append_right _)

variable (M : Machine C S) [DecidableEq S]

def presentationBound :=
  M.states.items.length + (M.constants.items.length + M.states.items.length ^ 2)

def testBound (t : Term C X) := M.presentationBound + (subterms t).length + 1

theorem test_subset (a : S) (t : Term C X) : (M.test a t).rules ⊆ M.rules := by
  intro e h
  rw [M.test_eq] at h
  split at h
  · exact h
  · contradiction

def testInput (a : S) (t : Term C X) : Goal.Input (M.test a t) (M.testBound t) where
  terms := (.fork t t :: subterms t) ++ M.witnesses.map literal
  ground := M.ground
  lhs := by
    have h := List.mem_append_left (M.witnesses.map literal)
      (List.mem_cons_of_mem (Data.fork t t) (subterms_mem t))
    rw [M.test_eq]
    cases M.representative a <;> exact h
  rhs := by
    rw [M.test_eq]
    cases hr : M.representative a with
    | none => exact List.mem_append_left _ (.head _)
    | some r =>
      exact List.mem_append_right _ (List.mem_map.mpr ⟨r,M.representative_mem_witnesses hr,rfl⟩)
  left e h := (M.cover_rules e (M.test_subset a t h)).1
  right e h := (M.cover_rules e (M.test_subset a t h)).2
  closed := closed_append (closed_dup t) (closed_literal M.closed_witnesses)
  closedGround := M.closed_ground
  termsBound := by
    rw [List.length_append,List.length_cons,List.length_map]
    have := M.length_witnesses
    unfold testBound presentationBound; omega
  groundBound := by
    have := M.length_ground
    unfold testBound presentationBound; omega
  rules := by
    rw [M.test_eq]
    cases M.representative a with
    | none => exact Nat.zero_le _
    | some r =>
      exact Nat.le_trans M.length_rules (by unfold testBound presentationBound; omega)

def compareBound (u v : Term C X) :=
  M.presentationBound + (subterms u).length + (subterms v).length

def compareInput (u v : Term C X) : Goal.Input (M.compare u v) (M.compareBound u v) where
  terms := subterms u ++ subterms v
  ground := M.ground
  lhs := List.mem_append_left _ (subterms_mem u)
  rhs := List.mem_append_right _ (subterms_mem v)
  left e h := (M.cover_rules e h).1
  right e h := (M.cover_rules e h).2
  closed := closed_append (closed_subterms _) (closed_subterms _)
  closedGround := M.closed_ground
  termsBound := by rw [List.length_append]; unfold compareBound; omega
  groundBound := Nat.le_trans M.length_ground (by unfold compareBound presentationBound; omega)
  rules := Nat.le_trans M.length_rules (by unfold compareBound presentationBound; omega)

end JCA.TreeTest.Machine
