import JCA.Programs.Slot

namespace JCA.Programs.Replays.Slot
open Pattern

variable {H : Type} {bad : Bool} {Q : Var → (P bad).Term H}

def Answer (bad : Bool) (Q : Var → (P bad).Term H) :=
  Answers ((P bad).embed D) ((P bad).embed (C bad)) (inst Q)

theorem slot_param (ok : Answer bad Q) :
    ∃ x, Q .q = hole x ∧ ¬ occurs x (Q .y) ∧ ¬ occurs x (Q .z) := by
  obtain ⟨g,⟨ρ,e⟩,h⟩ := (ok false).1
  obtain ⟨w,⟨θ,k⟩,j⟩ := (ok true).1
  have h₁ := (e .q).symm.trans ((d₁ bad _).mp h)
  have h₂ := (k .q).symm.trans ((d₂ bad _).mp j)
  cases eq : Q .q with
  | node s args =>
    rw [eq] at h₁ h₂
    cases (Tree.node.inj h₁).1.symm.trans (Tree.node.inj h₂).1
  | hole x =>
    rw [eq,eval] at h₂
    refine ⟨x,rfl,?_,?_⟩
    · intro occ
      have le := occurs_size occ θ
      rw [h₂,← k] at le
      exact Nat.not_le_of_lt (left_lt _ true _ _) le
    · intro occ
      have le := occurs_size occ θ
      rw [h₂,← k] at le
      exact Nat.not_le_of_lt (right_lt _ true _ _) le

/-- Even an instance at which neither arm opens must satisfy y = F(A,z).
    Changing q alone opens the first arm. -/
theorem rigid (ok : Answer bad Q) (g : (P bad).Indices) (h : inst Q g) :
    g .y = F bad (g .z) := by
  classical
  obtain ⟨x,eq,freeY,freeZ⟩ := slot_param ok
  obtain ⟨θ,e⟩ := h
  let ρ := fun u => if u = x then A bad else θ u
  have same (v : Var) (no : ¬ occurs x (Q v)) : (Q v).eval ρ = g v :=
    (congr_eval _ fun u occ => if_neg (show u ≠ x from fun same => no (same ▸ occ))).trans
      (e _).symm
  have post := (ok false).2 _ ⟨ρ,fun _ => rfl⟩ ((d₁ _ _).mpr (by simp [eq,eval,ρ]))
  exact (same .y freeY).symm.trans (((c₁ _ _).mp post).trans
    (congrArg (F bad) (same .z freeZ)))

theorem clash (w : (P true).Ty) : w ≠ F true w :=
  fun e => (Nat.lt_irrefl w.nodes) (by
    have lt := right_lt (P true) false (A true) w
    exact Nat.lt_of_lt_of_le lt (Nat.le_of_eq (congrArg Tree.nodes e.symm)))

theorem unsolvable : ¬ HasAnswer ((P true).embed D) ((P true).embed (C true)) := by
  rw [answers_are_patterns false (P true).xs.complete]
  rintro ⟨H,Q,ok⟩
  obtain ⟨g,h,pre⟩ := (ok true).1
  have eq : g .y = g .z := (c₂ _ _).mp ((ok true).2 _ h pre)
  exact clash _ (eq.symm.trans (rigid ok _ h))

theorem rejected (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    ¬ Core.Inhabits (P true) alphabet Γ inv := by
  rw [Core.typing alphabet (compiled true),(compiled true).translation]
  exact unsolvable

end JCA.Programs.Replays.Slot
