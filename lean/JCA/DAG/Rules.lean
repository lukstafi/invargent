import JCA.DAG.Graph

namespace JCA.DAG
variable {S X I : Type} {rank : S → Nat}

@[simp] theorem Space.all (u : Space I) (p : I → Bool) :
    u.list.all p ↔ ∀ i, p i := by simp [u.complete]

@[simp] theorem Space.any (u : Space I) (p : I → Bool) :
    u.list.any p ↔ ∃ i, p i := by simp [u.complete]

namespace Gate
variable [DecidableEq S] [DecidableEq X] [DecidableEq I]

/-- Congruence checks only the child pairs already in the table.
    A nullary constructor passes the empty test. -/
def together (R : I → I → Bool) : Gate rank X I → Gate rank X I → Bool
  | .input x, .input y => decide (x = y)
  | .node f a, .node g b =>
    if h : f = g then
      (Space.fin (rank f)).list.all fun i => R (a i) (b (Fin.cast (congrArg rank h) i))
    else false
  | _,_ => false

def descend (x y : I) : Gate rank X I → Gate rank X I → Bool
  | .node f a, .node g b =>
    if h : f = g then
      (Space.fin (rank f)).list.any fun i =>
        decide (a i = x) && decide (b (Fin.cast (congrArg rank h) i) = y)
    else false
  | _,_ => false

def agree : Gate rank X I → Gate rank X I → Bool
  | .node f _, .node g _ => decide (f = g)
  | _,_ => true

omit [DecidableEq I] in
theorem together_nodes (f : S) (a b : Fin (rank f) → I) (R : I → I → Bool) :
    together (rank := rank) (X := X) R (.node f a) (.node f b) ↔ ∀ i, R (a i) (b i) := by
  simp [together,Space.complete]

omit [DecidableEq X] in
theorem descend_nodes (f : S) (a b : Fin (rank f) → I) (i : Fin (rank f)) :
    descend (X := X) (a i) (b i) (.node f a) (.node f b) (rank := rank) := by
  simp [descend,Space.complete]
  exact ⟨i,rfl,rfl⟩

variable {R : I → I → Bool} {η : X → Tree rank} {v : I → Tree rank}
    {p q : Gate rank X I}

omit [DecidableEq I] in
theorem together_sound (η : X → Tree rank) (res : ∀ i j, R i j → v i = v j)
    (h : together R p q) : p.value η v = q.value η v := by
  cases p <;> cases q <;> simp [together] at h
  · rw [h]
  · rename_i f a g b
    by_cases e : f = g
    · subst g
      simp [Space.complete] at h
      rw [value,value]
      congr 1
      funext i; exact res _ _ (h i)
    · simp [e] at h

omit [DecidableEq X] in
theorem descend_sound {x y : I} (same : p.value η v = q.value η v)
    (h : descend x y p q) : v x = v y := by
  cases p <;> cases q <;> simp [descend] at h
  rename_i f a g b
  have e := (Tree.node.inj same).1
  subst g
  simp [Space.complete] at h
  obtain ⟨i,rfl,rfl⟩ := h
  exact congrFun (eq_of_heq (Tree.node.inj same).2) i

omit [DecidableEq I] [DecidableEq X] in
theorem agree_sound (same : p.value η v = q.value η v) : agree p q := by
  cases p <;> cases q <;> simp [agree]
  exact (Tree.node.inj same).1

end Gate
end JCA.DAG
