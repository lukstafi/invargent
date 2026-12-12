import JCA.RationalMGU.Graph

namespace JCA.Rational.Closure
variable {S V X : Type} {rank : S → Nat} (E : Constraint rank V) (xs : List V)
    (pick : X → V) (mem : ∀ x, pick x ∈ xs) {ρ z : Class E xs → Tree rank}

/-- Variables outside the finite system keep their supplied values. -/
noncomputable def read (z : Class E xs → Tree rank) (d : V → Tree rank)
    (x : V) : Tree rank := by
  classical
  exact if h : .hole x ∈ written E xs then z (key E xs _ h) else d x

theorem read_key (z : Class E xs → Tree rank) (d : V → Tree rank)
    {x : V} (h : .hole x ∈ written E xs) :
    read E xs z d x = z (key E xs _ h) := dif_pos h

theorem evaluate (ok : Compatible E xs) (run : Step (graph E xs pick mem) ρ z)
    (d : V → Tree rank) (p : Pattern rank V) (h : p ∈ written E xs) :
    eval (read E xs z d) p = z (key E xs p h) := by
  induction p with
  | hole x => exact read_key E xs z d h
  | node g args ih =>
    rw [eval,labels E xs pick mem ok run h]
    exact congrArg (Tree.node _) (funext fun j => ih j (child E xs h j))

theorem solution (ok : Compatible E xs) (run : Step (graph E xs pick mem) ρ z)
    (d : V → Tree rank) : Holds E (read E xs z d) := by
  intro e m
  obtain ⟨a,b⟩ := sides E xs m
  rw [evaluate E xs pick mem ok run d _ a,evaluate E xs pick mem ok run d _ b]
  exact congrArg z (Quotient.sound (Same.ax e m))

/-- Exact test at the level of the finite closure. No check excludes
    cycles. The only obstruction is a class with conflicting labels. -/
theorem satisfiable_iff (base : Tree rank) :
    (∃ θ, Holds E θ) ↔ Compatible E xs := by
  refine ⟨fun ⟨_,sat⟩ => compatible xs sat,?_⟩
  intro ok
  let P := graph E xs (fun i : Empty => i.elim) (fun i => i.elim)
  obtain ⟨z,run⟩ := step_exists P (fun _ => base)
  exact ⟨_,solution E xs _ _ ok run (fun _ => base)⟩

/-- For any projection onto the listed variables, the class graph
    parametrizes exactly the solutions. The pick map may repeat
    variables or request coordinates absent from the equations. -/
theorem projected {d : V → Tree rank} (wit : Holds E d) (v : X → Tree rank) :
    (∃ θ, Holds E θ ∧ ∀ x, v x = θ (pick x)) ↔ Inst (graph E xs pick mem) v := by
  constructor
  · rintro ⟨θ,sat,eq⟩
    exact ⟨_,_,from_solution E xs pick mem sat,eq⟩
  · rintro ⟨a,t,run,eq⟩
    refine ⟨_,solution E xs pick mem (compatible xs wit) run d,?_⟩
    intro x
    exact (eq x).trans (read_key E xs t d (variable_mem E xs (mem x))).symm

end JCA.Rational.Closure
