import InvarGenT.Multi.Linear

/- A linear bound per witness on expanded trees. Each update may have
   many public inputs and at most one hidden occurrence across all
   comparisons defining the same output. -/
namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

def template (d : Direction) (x : Name) :=
  Normal.chain (!d.bit) (D.sources d x)

def copies : Tree p → Nat
  | .name x => if x ∈ D.hidden then 1 else 0
  | .meet l r | .join l r => copies l + copies r
  | _ => 0

def SingleUse (d : Direction) (k : Nat) :=
  ∀ x ∈ D.hidden, D.copies (D.template d x) ≤ 1 ∧ treeNodes (D.template d x) ≤ k+1

instance (d : Direction) (k : Nat) : Decidable (D.SingleUse d k) := by
  unfold SingleUse
  infer_instance

theorem advance_template (d : Direction) (t : Terms p) (x : Name) :
    D.advance d t x = D.subst t (D.template d x) := by
  rw [advance,template]
  generalize D.sources d x = xs
  induction xs with
  | nil => cases d <;> rfl
  | cons y ys ih =>
    cases ys with
    | nil => rfl
    | cons z zs =>
      rw [List.map_cons,List.map_cons,Normal.chain,Normal.chain]
      rw [List.map_cons] at ih
      cases d <;> simp only [Direction.bit,Bool.not_false,Bool.not_true,if_true,
        Bool.false_eq_true,if_false,subst] at * <;> rw [ih]

theorem subst_size {t : Terms p} {k : Nat} (small : ∀ x, treeNodes (t x) ≤ k+1)
    (s : Tree p) : treeNodes (D.subst t s) ≤ treeNodes s + D.copies s * k := by
  induction s with
  | name x =>
    by_cases h : x ∈ D.hidden
    · simp only [subst,if_pos h,treeNodes,copies,Nat.one_mul]
      rw [Nat.add_comm]
      exact small x
    · simp [subst,h,copies,treeNodes]
  | meet l r ih jh | join l r ih jh =>
    simp only [subst,treeNodes,copies,Nat.add_mul]
    omega
  | _ => simp [subst,copies]

theorem expanded {d : Direction} {k : Nat} (one : D.SingleUse d k) (n : Nat) (x : Name) :
    treeNodes (D.rounds d n x) ≤ n*k+1 := by
  induction n generalizing x with
  | zero => cases d <;> simp [rounds,extreme,treeNodes]
  | succ n ih =>
    rw [rounds,advance_template,Nat.succ_mul]
    by_cases active : x ∈ D.hidden
    · apply Nat.le_trans (D.subst_size ih _)
      obtain ⟨uses,small⟩ := one x active
      have mul := Nat.mul_le_mul_right (n*k) uses
      rw [Nat.one_mul] at mul
      omega
    · simp only [template,sources,if_neg active,Normal.chain]
      cases d <;> simp [Direction.bit,subst,treeNodes]

theorem expanded_direct {d : Direction} {k : Nat} (one : D.SingleUse d k) (x : Name) :
    treeNodes (D.direct d x) ≤ D.hidden.length*k+1 := D.expanded one _ x

end InvarGenT.Lattice.Multi.Task
