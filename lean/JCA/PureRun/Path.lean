import JCA.PureRun.Shared

namespace JCA.PureRun.Shared
open Pattern
open GroundPin renaming Alphabet → Kit
variable {S X I : Type} {rank : S → Nat} (A : Kit rank)
    {G : DAG.Graph rank X I} {t : I → Pattern rank X}
    (den : G.Denotes t) {i : I}
include den

/-- Any gate denoting a positive spine must expose all the pointers
    of the wrapping symbol, including a pointer to its predecessor. -/
theorem predecessor {n : Nat} (root : t i = lift (A.spine (n+1))) :
    (G.read i).children.length = rank A.g ∧ ∃ j, t j = lift (A.spine n) := by
  rw [den] at root
  change (G.read i).term t = lift (A.wrap (A.spine n)) at root
  rw [GroundPin.Alphabet.wrap,lift] at root
  cases e : G.read i with
  | input x => rw [e,DAG.Gate.term] at root; contradiction
  | node s a =>
    rw [e,DAG.Gate.term] at root
    have eq := (Pattern.node.inj root).1
    subst s
    have args := eq_of_heq (Pattern.node.inj root).2
    refine ⟨List.length_ofFn, a A.first,?_⟩
    simpa only [if_pos rfl] using congrFun args A.first

theorem path {n : Nat} (root : t i = lift (A.spine n)) :
    ∀ j, j ≤ n → ∃ a, t a = lift (A.spine j) := by
  induction n generalizing i with
  | zero =>
    intro j h
    exact ⟨i,by rw [show j = 0 by omega,root]⟩
  | succ n ih =>
    intro j h
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · exact ⟨i,by rw [eq,root]⟩
    · obtain ⟨a,ha⟩ := (predecessor A den root).2
      exact ih ha j (Nat.le_of_lt_succ lt)

omit den in
theorem different {a b : Nat} (eq : (lift (A.spine a) : Pattern rank X) = lift (A.spine b)) :
    a = b := by
  have e := congrArg (fun p => A.length (Pattern.eval (fun _ => A.base) p)) eq
  simpa only [eval_lift,A.length_spine] using e

omit den in
theorem peak_in (p : Packet) : ∃ x, p.height x = peak p.labels := by
  have hit (a : Nat) (xs : List Nat) : peak (a::xs) ∈ a::xs := by
    induction xs generalizing a with
    | nil => simp [peak]
    | cons b xs ih =>
      rw [peak]
      rcases Nat.le_total a (peak (b::xs)) with lt|ge
      · rw [Nat.max_eq_right lt]
        exact .tail _ (ih b)
      · rw [Nat.max_eq_left ge]
        exact .head _
  have mem := List.mem_iff_getElem?.mp (hit 0 p.heights)
  obtain ⟨i,e⟩ := mem
  obtain ⟨h,eq⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨⟨i,h⟩,eq⟩

end JCA.PureRun.Shared
