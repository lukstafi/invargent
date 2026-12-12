import InvarGenT.Progress.Matrix

namespace InvarGenT.Progress
open Runtime

/-- Detect a use of a name where arithmetic forces its type. -/
def reads (x : Name) : Expr → Bool
  | .var y => x == y
  | .add a b => reads x a || reads x b
  | .scale _ a => reads x a
  | _ => false

theorem read_forces {x : Name} {t : Ty} {Γ : Env} {mode : Mode} {inv : Invariant}
    {e : Expr} {n} (typed : Judgment inv mode false (Γ.extend [(x,t)]) e (.int n))
    (used : reads x e) : ∃ k, t = .int k := by
  induction e generalizing n with
  | var y =>
    obtain rfl := eq_of_beq (show (x == y) = true from used)
    cases typed with
    | var h =>
      simp only [Env.extend,List.lookup_cons,beq_self_eq_true,if_true] at h
      exact ⟨_,h.symm⟩
  | add a b l r =>
    cases typed with
    | add ha hb => exact ((Bool.or_eq_true ..).mp used).elim (l ha) (r hb)
  | scale k a ih =>
    cases typed with
    | scale _ h => exact ih h used
  | _ => contradiction

namespace Matrix
variable (A : Matrix)

def requiresInt : Prop :=
  ∃ i x j, A.p i = .bind x ∧ (reads x (A.l i j) ∨ reads x (A.r i j))

variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External}

theorem integer {c Γ t u} {e : Fin A.rows → Expr}
    (arms : ∀ i, Branch inv mode c c Γ (A.p i) (A.l i) (A.r i) (e i) t u)
    (acc : AccurateAt mode inv ext heap) {v} (value : HasAt mode inv ext heap v t)
    (need : A.requiresInt) : ∃ k, t = .int k := by
  obtain ⟨i,x,j,bind,used⟩ := need
  have h := arms i
  rw [bind] at h
  cases h with
  | arm _ go =>
    have facts : Facts inv c t [(x,t)] := by
      refine fun _ => ⟨acc _ _ value,?_⟩
      intro pair m
      obtain rfl := List.mem_singleton.mp m
      exact acc _ _ value
    cases go _ (.bind x t) facts with
    | guards _ _ l r _ => exact used.elim (read_forces (l j)) (read_forces (r j))

end Matrix
end InvarGenT.Progress
