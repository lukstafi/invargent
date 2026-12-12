import JCA.Chains.Graphs

namespace JCA.Chains
variable {I C X Y : Type}

def Data.nodes : Data C → Nat
  | .leaf _ => 1
  | .fork l r => l.nodes + r.nodes + 1

/-- Count all original syntax and omit just the fresh tuple nodes. -/
def payload : Open I C Y → Nat
  | .hole _ | .node (.atom _ _) _ => 1
  | .node .nil _ => 0
  | .node .fork xs => payload (xs ⟨0,by simp [arity]⟩) +
      payload (xs ⟨1,by simp [arity]⟩) + 1
  | .node .cell xs => payload (xs ⟨0,by simp [arity]⟩) +
      payload (xs ⟨1,by simp [arity]⟩)

@[simp] theorem payload_paint (i : I) (t : Term C X) : payload (paint i t) = t.nodes := by
  induction t with
  | leaf x => cases x <;> rfl
  | fork l r ih jh =>
    change payload (paint i l) + payload (paint i r) + 1 = _
    rw [ih,jh,Data.nodes]

@[simp] theorem payload_copy (i : I) (t : Data C) : payload (copy i t) = t.nodes := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change payload (copy i l) + payload (copy i r) + 1 = _
    rw [ih,jh,Data.nodes]

theorem payload_pack (xs : List (Open I C Y)) :
    payload (pack xs) = (xs.map payload).sum := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    change payload t + payload (pack xs) = _
    rw [ih,List.map_cons,List.sum_cons]

/-- Each occurrence of a source goal is paired with its own colour,
    in input order. Each node of its tree contributes one payload node. -/
theorem System.occurrences (R : System I C X) (first : I) :
    payload (R.leftGoal .test) + payload (R.rightGoal first .test) =
      (R.goalsWritten.map Data.nodes).sum := by
  simp only [leftGoal,rightGoal,payload_pack,List.map_map,Function.comp_def,payload_paint,
    goalsWritten]
  induction R.goals.items with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.flatMap_cons,List.map_cons,List.map_append,List.map_nil,
      List.cons_append,List.nil_append,List.sum_cons,List.sum_nil]
    omega

end JCA.Chains
