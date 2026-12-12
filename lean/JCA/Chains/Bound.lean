import JCA.Chains.Graphs

namespace JCA.Chains.System

/-- Cost of the intermediate system on a source of input bound n. -/
def chainBound (n : Nat) := 20*(n*n) + 14*n + 7

namespace Input
variable {I C X : Type} {R : System I C X} {n : Nat} (B : R.Input n) (first : I)

include B

theorem tuple_length_bound :
    (R.tupleTable first).length ≤ 12*(n*n) + 12*n + 6 := by
  have localBound (g : Goal) (_ : g ∈ allGoals.items) :
      (tupleNodes (R.leftItems g) ++ tupleNodes (R.rightItems first g)).length ≤
        4*(n*n) + 4*n + 2 := by
    have h := B.goals
    have k := B.data_length
    cases g <;> simp only [List.length_append,tuple_length,leftItems,rightItems,List.length_map]
      <;> omega
  have bound := Binary.Graph.length_flatMap _ _ _ localBound
  rw [show allGoals.items.length = 3 from rfl] at bound
  unfold tupleTable
  omega

theorem written_bound : (B.written first).length ≤ 13*(n*n) + 12*n + 6 := by
  have headSize (i : I) (_ : i ∈ R.goals.items) :
      (B.terms.map (paint i)).length ≤ n := by simpa using B.termsBound
  have head := Nat.le_trans (Binary.Graph.length_flatMap _ _ _ headSize)
    (Nat.mul_le_mul_right n B.goals)
  have tail := B.tuple_length_bound first
  rw [written,List.length_append]
  omega

theorem assumptions_bound : (B.assumptions first).length ≤ 7*(n*n) + 2*n := by
  have headSize (i : I) (_ : i ∈ R.goals.items) :
      (B.ground.map (copy i)).length ≤ n := by simpa using B.groundBound
  have head := Nat.le_trans (Binary.Graph.length_flatMap _ _ _ headSize)
    (Nat.mul_le_mul_right n B.goals)
  have tail := Binary.Graph.length_flatMap R.table (R.ends first) 2
    (fun _ _ => Nat.le_refl 2)
  have table := B.table_length
  rw [assumptions,List.length_append]
  omega

variable [DecidableEq I] [DecidableEq C]

/-- A downward closed graph for every term of the three-goal system.
    The width is two, even for tuples of unbounded length. -/
def chained : (R.index first).Input (chainBound n) where
  terms := B.written first
  ground := B.assumptions first
  lhs g := List.mem_append_right _ (R.left_mem first g (by
    change R.leftGoal g ∈ _
    rw [← R.pack_left g]
    exact tuple_root _))
  rhs g := List.mem_append_right _ (R.right_mem first g (by
    change R.rightGoal first g ∈ _
    rw [← R.pack_right first g]
    exact tuple_root _))
  left _ _ h := (B.endpoints first (R.lookup_ok first h)).1
  right _ _ h := (B.endpoints first (R.lookup_ok first h)).2
  closed g xs mem j := B.written_closed first (.node g xs) mem j
  closedGround g xs mem j := B.assumptions_closed first (.node g xs) mem j
  size := by
    have := B.written_bound first
    have := B.assumptions_bound first
    unfold chainBound
    omega
  width g := by
    change arity g ≤ chainBound n
    cases g <;> simp only [arity,chainBound] <;> omega
  tags := by
    have := B.tags_bound
    unfold chainBound
    omega
  data := by
    change R.data.items.length ≤ _
    have := B.data_length
    unfold chainBound
    omega
  goals := by change 3 ≤ _; unfold chainBound; omega

/-- Including the extra goal for the reference colour, a single
    acyclic binary circuit stores the eight packed roots. -/
theorem circuit :
    ∃ m ≤ Binary.Problem.Index.graphBound (chainBound (n+1)),
      ∃ c : Binary.Graph.Circuit (R.augment.target none).Var m,
        c.outputs.length = 8 ∧ c.Renders (Binary.roots R.compile.reduce) :=
  (B.augment.chained none).circuit

end Input
end JCA.Chains.System
