import JCA.Partition.Source

namespace JCA.Partition.Instance
open Pattern

variable {S : Type} {rank : S → Nat} {R : Instance} {f : R.Item → R.Group}

/-- Give each unit of weight the next index after the distinguished
    input of its group. -/
def position (balanced : R.Balanced f) (t : R.Token) : Fin R.capacity :=
  ⟨(R.bucket f (f t.row)).idxOf t,by
    have mem := (R.mem_bucket f t _).mpr rfl
    have lt := List.idxOf_lt_length mem
    rwa [R.bucket_size,balanced] at lt⟩

theorem filled (balanced : R.Balanced f) (j : R.Group) (s : Fin R.capacity) :
    ∃ t : R.Token, f t.row = j ∧ position balanced t = s := by
  have lt : s.val < (R.bucket f j).length := by rw [R.bucket_size,balanced]; exact s.isLt
  let t := (R.bucket f j)[s.val]'lt
  have eq : f t.row = j := (R.mem_bucket f t j).mp (List.getElem_mem lt)
  refine ⟨t,eq,Fin.ext ?_⟩
  change (R.bucket f (f t.row)).idxOf t = s.val
  rw [eq]
  exact index_at (R.bucket_nd f j) _ lt

def copy (balanced : R.Balanced f) (y : R.Output) : R.Input :=
  ⟨f y.row,Fin.cases 0 (fun u => (position balanced ⟨y.row,u⟩).succ) y.pos⟩

/-- The strategy uses bare names in both blocks. -/
def body (rank : S → Nat) (balanced : R.Balanced f) (v : R.Var) : Pattern rank R.Var :=
  if a : R.inputs.length ≤ v.val then
    let y := R.outputs[v.val-R.inputs.length]'(by
      have : v.val < R.inputs.length + R.outputs.length := v.isLt
      omega)
    hole (R.input (copy balanced y))
  else hole v

theorem body_input (balanced : R.Balanced f) (i : R.Input) :
    body rank balanced (R.input i) = hole (R.input i) := by
  rw [body,dif_neg (Nat.not_le_of_gt (R.universal i))]

theorem body_output (balanced : R.Balanced f) (y : R.Output) :
    body rank balanced (R.output y) = hole (R.input (copy balanced y)) := by
  rw [body,dif_pos (Nat.le_of_not_gt (R.existential y))]
  dsimp only [output]
  simp only [Nat.add_sub_cancel_left]
  rw [lookup (show y ∈ R.outputs from mem_slots y)]

theorem body_scope (balanced : R.Balanced f) : Strategy R.U (body rank balanced) := by
  constructor
  · intro v h
    obtain ⟨i,rfl⟩ := (R.prefix_shape v).1.mp h
    exact body_input balanced i
  · intro v late x occurs
    obtain ⟨y,rfl⟩ := (R.prefix_shape v).2.mp late
    rw [body_output] at occurs
    have eq : x = R.input (copy balanced y) := occurs
    subst x
    exact ⟨R.universal _,R.prior _ _⟩

theorem premise_copy (balanced : R.Balanced f) (t : R.Token) (θ : R.Var → Tree rank) :
    ((R.premise rank t).map (body rank balanced)).lhs.eval θ =
      θ (R.h (f t.row) 0) ∧
    ((R.premise rank t).map (body rank balanced)).rhs.eval θ =
      θ (R.h (f t.row) (position balanced t).succ) := by
  simp only [premise,y,Eqn.map,sub,body_output,eval]
  exact ⟨rfl,rfl⟩

/-- The substituted premise has exactly the solutions of the conclusion. -/
theorem copy_exact (balanced : R.Balanced f) (θ : R.Var → Tree rank) :
    Holds ((R.D rank).map (Eqn.map (body rank balanced))) θ ↔
    Holds ((R.C rank).map (Eqn.map (body rank balanced))) θ := by
  simp only [Holds,D,C,List.forall_mem_map]
  constructor
  · intro premise step _
    obtain ⟨t,eq,s⟩ := filled balanced step.row step.pos
    have forced := premise t (mem_slots t)
    rw [(premise_copy balanced t θ).1,(premise_copy balanced t θ).2,eq,s] at forced
    simp only [conclusion,Eqn.map,sub,h,body_input,eval]
    exact forced
  · intro conclusion t _
    rw [(premise_copy balanced t θ).1,(premise_copy balanced t θ).2]
    have eq := conclusion ⟨f t.row,position balanced t⟩ (mem_slots _)
    simp only [Instance.conclusion,Eqn.map,sub,h,body_input,eval] at eq
    exact eq

theorem forward (A : Alphabet rank) (solution : R.Feasible) : R.Target rank := by
  obtain ⟨f,balanced⟩ := solution
  apply (term_strategy _ A _ _).mpr
  refine ⟨_,body_scope balanced,(check_iff A).mp ⟨⟨fun _ => A.base,?_⟩,
    fun θ => (copy_exact balanced θ).mp⟩⟩
  rw [copy_exact]
  simp [Holds,C,steps,conclusion,h,Eqn.map,sub,body_input,eval]

end JCA.Partition.Instance
