import JCA.Restricted.Solve
import JCA.Restricted.Residual
import JCA.Restricted.Shallow

namespace JCA.Restricted
open Programs Pattern Branching

variable {S X H Z : Type} {r : S → Nat} {P : Program r X}

private theorem copied (Q : Z → Pattern r H) (pos : H → Z) (at_pos : ∀ y, Q (pos y) = hole y)
    (disjoint : ∀ x y v, occurs v (Q x) → occurs v (Q y) → x = y)
    {x : Z} {v : H} (o : occurs v (Q x)) : Q x = hole v := by
  have eq := disjoint x (pos v) v o (by rw [at_pos]; rfl)
  rw [eq,at_pos]

private theorem linear (xs : List Z) (nd : xs.Nodup)
    (Q : Z → Pattern r H) (pos : H → Z) (at_pos : ∀ y, Q (pos y) = hole y)
    (disjoint : ∀ x y v, occurs v (Q x) → occurs v (Q y) → x = y) :
    Linear xs (fun z => P.extend.term (Q z)) := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [Linear,List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨?_,ih rest,?_⟩
    · by_cases h : ∃ v, occurs v (Q x)
      · obtain ⟨v,o⟩ := h
        rw [copied Q pos at_pos disjoint o]
        exact (show [v].Nodup by simp)
      · have none : (P.extend.term (Q x)).vars = [] := List.eq_nil_iff_forall_not_mem.mpr
          fun y e => h ⟨y,P.extend.occurs_of_term ((mem_vars ..).mp e)⟩
        rw [none]
        exact List.nodup_nil
    · rintro v h _ k rfl
      obtain ⟨y,m,e⟩ := List.mem_flatMap.mp k
      have eq := disjoint x y v (P.extend.occurs_of_term ((mem_vars ..).mp h))
        (P.extend.occurs_of_term ((mem_vars ..).mp e))
      exact out (eq.symm ▸ m)

/-- With residual positions, the distinction between repetitions
    inside an index and sharing across indices vanishes. A variable at
    any position would also occur at its own bare residual position. -/
theorem Residual.independent (a : Residual P) (h : NoCross P) : Independent P :=
  fun i => ⟨linear (P := P) _ P.xs.unique (P.K i) (a.arg i) (a.at_K i) (h i).1,
    linear (P := P) _ (P.beta i).unique (P.U i) (a.field i) (a.at_U i) (h i).2⟩

/-- The shallow lower bound lies strictly outside the literal MGU
    image. The right-hand γ names only occur beneath a constructor. -/
theorem Shallow.Spec.not_residual (B : Shallow.Spec X H) [DecidableEq H] :
    ¬ Nonempty (Residual B.program) := by
  rintro ⟨a⟩
  have e := a.at_U false (.inr (.inr ()))
  change B.U false _ = _ at e
  generalize a.field false (.inr (.inr ())) = y at e
  cases y <;> cases e

variable {D C : Bool → Constraint r X} (A : Prepared D C)

/-- This property holds for the literal pair of idempotent MGUs
    in the paper, regardless of the unification traces. -/
noncomputable def image : Residual A.program where
  arg _ y := y.val
  field _ z := z.val
  at_K i := (A.premise i).residual
  at_U i := (A.body i).residual

theorem image_independent (h : NoCross A.program) : Independent A.program :=
  (image A).independent h

variable [DecidableEq S] [DecidableEq X]
    [∀ i, DecidableEq (A.program.β i)] [∀ i, DecidableEq (A.program.γ i)]

theorem image_iff (h : NoCross A.program) (syms : Roster S) :
    (∃ Q, solve A.program syms = .yes Q) ↔
      HasAnswer (A.program.embed D) (A.program.embed C) :=
  (solve_prefix A.program syms (.inr (.inr (.inl (image_independent A h))))).trans
    A.compiles.raw_equations

end JCA.Restricted
