import JCA.LinearExamples.Retain

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

variable (K : List (Term rank m)) (η : Inputs rank m)

def values :=
  List.ofFn η ++ (K ++ K.flatMap Generators.children).map (eval η)

theorem length_values (arity : ∀ g, rank g ≤ r) :
    (values K η).length ≤ m + K.length * (r+1) := by
  simp only [values,List.length_append,List.length_map,List.length_ofFn,Nat.mul_succ]
  rw [Nat.add_comm K.length]
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Generators.length_bound
  intro p
  cases p with
  | hole => exact Nat.zero_le _
  | node g args => simpa [Generators.children] using arity g

theorem marked {t} (h : t ∈ K) : t.eval η ∈ values K η :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_append_left _ h,rfl⟩)

theorem inputs (i : Fin m) : η i ∈ values K η :=
  List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

/-- An inspected constructor can border a blank. Mark each immediate
    child so that projection may stop there. -/
def plan (packing : Packing rank) (choices : Choices rank)
    (correct : Correct (· ∈ values K η) choices) : Plan η where
  packing := packing
  marks := values K η
  inputs := inputs K η
  fixed v := ∃ (g : S) (args : Fin (rank g) → Term rank m),
    node g args ∈ K ∧ (node g args).eval η = v
  children := by
    intro g xs fix
    obtain ⟨a,args,mem,h⟩ := fix
    obtain rfl := (Tree.node.inj h).1
    obtain rfl := eq_of_heq (Tree.node.inj h).2
    intro j
    have part : args j ∈ K.flatMap Generators.children :=
      List.mem_flatMap.mpr ⟨_,mem,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_append_right _ part,rfl⟩)
  choices := choices
  correct := correct

theorem plan_preserves (packing : Packing rank) (choices : Choices rank)
    (correct : Correct (· ∈ values K η) choices) :
    Preserves K (plan K η packing choices correct).project := by
  let Q := plan K η packing choices correct
  refine ⟨Q.hole,?_⟩
  intro g args mem
  exact Q.keep (g := g) (args := args) ⟨g,args,mem,rfl⟩

theorem roots (W : Written D C) (P : Tuple rank n m) (M : List (Term rank m)) :
    Marked (· ∈ values (retain W P M) η) η (D.map (Eqn.map P)) := by
  intro f mf
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
  exact marked _ _ (written W P M (W.premise _ mem).1)

end JCA.LinearExamples
