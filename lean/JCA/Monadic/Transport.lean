import JCA.Monadic.Components

namespace JCA.Monadic
variable {A C H : Type}

/-- Cancel the common prefix of the old and new words. -/
def residual [DecidableEq A] : List A → List A → List A × List A
  | a::u, b::v => if a = b then residual u v else (a::u,b::v)
  | u, v => (u,v)

theorem residual_cancel [DecidableEq A] (p u v : List A) :
    residual (p ++ u) (p ++ v) = residual u v := by
  induction p <;> simp_all [residual]

theorem residual_restore [DecidableEq A] (u v : List A) :
    let r := residual u v
    (u.take (u.length - r.1.length)) ++ r.2 = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [residual]
  | cons a u ih =>
    cases v with
    | nil => simp [residual]
    | cons b v =>
      by_cases e : a = b
      · subst b
        have le (x y : List A) : (residual x y).1.length ≤ x.length := by
          induction x generalizing y with
          | nil => cases y <;> simp [residual]
          | cons h x ih =>
            cases y with
            | nil => simp [residual]
            | cons k y =>
              by_cases eq : h = k
              · simp [residual,eq,Nat.le_succ_of_le (ih y)]
              · simp [residual,eq]
        have l := le u v
        simp only [residual,if_true,List.length_cons]
        rw [show u.length + 1 - (residual u v).1.length =
          (u.length - (residual u v).1.length) + 1 by omega]
        simp [ih v]
      · simp [residual,e]

variable [DecidableEq A]

def change (u v : Ground A C) := (residual u.1 v.1,v.2)

theorem change_add (p : List A) (u v : Ground A C) :
    change (add p u) (add p v) = change u v := by simp [change,add,residual_cancel]

theorem change_inj {u v w : Ground A C} (eq : change u v = change u w) : v = w := by
  obtain ⟨f,g⟩ := Prod.mk.inj eq
  apply Prod.ext _ g
  have h := residual_restore u.1 v.1
  rw [f] at h
  exact h.symm.trans (residual_restore u.1 w.1)

variable {θ ρ : H → Ground A C} {d c : Rows A C H}

def diff (θ ρ : H → Ground A C) (l : Leaf C H) := change (read θ l) (read ρ l)

theorem diff_eq (θ ρ : H → Ground A C) (t : Term A C H) :
    diff θ ρ t.leaf = change (t.value θ) (t.value ρ) := (change_add ..).symm

theorem preserved (a : holds d θ) (b : holds d ρ) :
    ConstantOn (edges d) (diff θ ρ) := by
  rw [ConstantOn,edges,List.forall_mem_map]
  intro p m
  rw [diff_eq,diff_eq,a p m,b p m]

theorem transport [DecidableEq C] [DecidableEq H] (link : Linked d c)
    (a : holds d θ) (b : holds d ρ) (old : holds c θ) : holds c ρ := by
  have same := transfers link (preserved a b)
  rw [ConstantOn,edges,List.forall_mem_map] at same
  intro p m
  have eq := same _ m
  rw [diff_eq,diff_eq,old p m] at eq
  exact change_inj eq

end JCA.Monadic
