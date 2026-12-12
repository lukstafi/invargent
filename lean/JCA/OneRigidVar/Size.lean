import JCA.OneRigidVar.Converse

/- A shared input certificate for the single goal representing a regular test.
   The normal anchor and both children of the other anchor are witnesses. -/
namespace JCA.OneRigidVar.Anchor
open Chains TreeTest

variable {C S X A : Type}

private theorem prepend {xs : List (Data A)} (c : ClosedList xs) {l r : Data A}
    (hl : l ∈ xs) (hr : r ∈ xs) : ClosedList (.fork l r :: xs) := by
  intro u v m
  rcases List.mem_cons.mp m with e|h
  · cases e
    exact ⟨.tail _ hl,.tail _ hr⟩
  · exact (c u v h).imp (.tail _) (.tail _)

variable (M : Machine C S) [DecidableEq S] (base : C)

def terms (t : Term C X) : List (Term C X) :=
  wrap (normal M base) t :: wrap (other M base) t ::
  literal (other M base) :: (subterms t ++ M.witnesses.map literal)

theorem closed (t : Term C X) : ClosedList (terms M base t) := by
  let xs := subterms t ++ M.witnesses.map (literal (X := X))
  have written {x} (h : x ∈ M.witnesses) : literal x ∈ xs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
  have ht : t ∈ xs := List.mem_append_left _ (subterms_mem _)
  have c : ClosedList xs := by
    intro l r m
    rcases List.mem_append.mp m with left|right
    · exact (closed_subterms t _ _ left).imp (List.mem_append_left _) (List.mem_append_left _)
    obtain ⟨u,hu,he⟩ := List.mem_map.mp right
    cases u with
    | leaf => contradiction
    | fork a b =>
      obtain ⟨rfl,rfl⟩ := Data.fork.inj he
      exact (M.closed_witnesses _ _ hu).imp written written
  have a : ClosedList (literal (other M base) :: xs) :=
    prepend c (written (pivot_mem M base)) (written (pivot_mem M base))
  exact prepend (prepend a (.head _) (.tail _ ht))
    (.tail _ (.tail _ (written (normal_mem M base)))) (.tail _ (.tail _ ht))

def width (s c nodes : Nat) := 2*s + (c + (2*s)^2) + nodes + 3

variable (accept : S → Bool) (t : Term C X)

def input : (equation M base accept t).Input
    (width M.states.items.length M.constants.items.length (subterms t).length) where
  terms := terms M base t
  ground := (extend M base accept).ground
  lhs := .head _
  rhs := .tail _ (.head _)
  left e h := ((extend M base accept).cover_rules e h).1
  right e h := ((extend M base accept).cover_rules e h).2
  closed := closed M base t
  closedGround := (extend M base accept).closed_ground
  termsBound := by
    simp only [terms,List.length_cons,List.length_append,List.length_map,width]
    have := M.length_witnesses
    omega
  groundBound := by
    have h := (extend M base accept).length_ground
    rw [states] at h
    change _ ≤ 2*M.states.items.length + (M.constants.items.length + (2*M.states.items.length)^2) at h
    unfold width
    omega
  rules := by
    have := rules M base accept t
    unfold width
    omega

end JCA.OneRigidVar.Anchor
