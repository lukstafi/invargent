import JCA.Partition.Triples

namespace JCA.Partition
open Pattern
variable {S X Y : Type} {rank : S → Nat}

/-- The same reduction collapses on a branching signature. A single
    equation between packed lists tests every required equality. -/
structure Branch (rank : S → Nat) where
  base : Tree rank
  symbol : S
  binary : 2 ≤ rank symbol

namespace Branch
variable (K : Branch rank)

def pack (f : Y → X) : List Y → Pattern rank X
  | [] => lift K.base
  | y :: ys => node K.symbol fun i => if i.val = 0 then hole (f y) else pack f ys

theorem support (f : Y → X) {ys : List Y} {x : X} (h : occurs x (K.pack f ys)) :
    ∃ y ∈ ys, x = f y := by
  induction ys with
  | nil => exact (no_lift _ _ h).elim
  | cons y ys ih =>
    rw [pack,occurs] at h
    obtain ⟨i,h⟩ := h
    split at h
    · exact ⟨y,.head _,h⟩
    · obtain ⟨z,mem,eq⟩ := ih h
      exact ⟨z,.tail _ mem,eq⟩

theorem eq_iff (f g : Y → X) (θ : X → Tree rank) (ys : List Y) :
    (K.pack f ys).eval θ = (K.pack g ys).eval θ ↔ ∀ y ∈ ys, θ (f y) = θ (g y) := by
  induction ys with
  | nil => simp [pack]
  | cons y ys ih =>
    rw [pack,pack,eval,eval,List.forall_mem_cons,← ih]
    constructor
    · intro h
      have eq := eq_of_heq (Tree.node.inj h).2
      have := K.binary
      exact ⟨congrFun eq ⟨0,by omega⟩,congrFun eq ⟨1,by omega⟩⟩
    · rintro ⟨l,r⟩
      congr 1
      funext i
      split
      · exact l
      · exact r

variable (R : Instance)

def side (left : Bool) (s : R.Step) : R.Var :=
  R.h s.row (if left then 0 else s.pos.succ)

def body (v : R.Var) : Pattern rank R.Var :=
  if a : R.inputs.length ≤ v.val then
    let y := R.outputs[v.val-R.inputs.length]'(by
      have : v.val < R.inputs.length + R.outputs.length := v.isLt
      omega)
    K.pack (side R (y.pos.val == 0)) R.steps
  else hole v

@[simp] theorem input (i : R.Input) :
    K.body R (R.input i) = hole (R.input i) := by
  rw [body,dif_neg (Nat.not_le_of_gt (R.universal i))]

@[simp] theorem output (y : R.Output) :
    K.body R (R.output y) = K.pack (side R (y.pos.val == 0)) R.steps := by
  rw [body,dif_pos (Nat.le_of_not_gt (R.existential y))]
  dsimp only [Instance.output]
  apply congrArg (fun z : R.Output => K.pack (side R (z.pos.val == 0)) R.steps)
  simp only [Nat.add_sub_cancel_left]
  exact lookup (show y ∈ R.outputs from mem_slots y)

theorem scope : Strategy R.U (K.body R) := by
  constructor
  · intro v h
    obtain ⟨i,rfl⟩ := (R.prefix_shape v).1.mp h
    exact K.input _ _
  · intro v late x occ
    obtain ⟨y,rfl⟩ := (R.prefix_shape v).2.mp late
    rw [output] at occ
    obtain ⟨s,_,rfl⟩ := K.support _ occ
    exact ⟨R.universal _,R.prior _ _⟩

theorem pack_test (θ : R.Var → Tree rank) :
    Holds ((R.C rank).map (Eqn.map (K.body R))) θ ↔
    (K.pack (side R true) R.steps).eval θ = (K.pack (side R false) R.steps).eval θ := by
  rw [K.eq_iff]
  simp [Holds,Instance.C,Instance.conclusion,Eqn.map,sub,Instance.h,side,eval]

theorem every_test (t : R.Token) (θ : R.Var → Tree rank) :
    ((R.premise rank t).map (K.body R)).lhs.eval θ =
      ((R.premise rank t).map (K.body R)).rhs.eval θ ↔
    Holds ((R.C rank).map (Eqn.map (K.body R))) θ := by
  rw [K.pack_test]
  simp [Instance.premise,Eqn.map,sub,Instance.y]

theorem exact_test (θ : R.Var → Tree rank) :
    Holds ((R.D rank).map (Eqn.map (K.body R))) θ ↔
    Holds ((R.C rank).map (Eqn.map (K.body R))) θ := by
  conv => lhs; simp only [Holds,Instance.D,List.forall_mem_map]
  constructor
  · intro h
    by_cases empty : R.tokens = []
    · have eq : R.steps.length = R.tokens.length :=
        R.counts.2.2.2.trans R.counts.2.2.1.symm
      rw [empty,List.length_nil] at eq
      have nil := List.eq_nil_of_length_eq_zero eq
      simp [Holds,Instance.C,nil]
    · obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ empty
      exact (K.every_test R t θ).mp (h t mem)
  · exact fun h t _ => (K.every_test R t θ).mpr h

include K in
theorem always (A : Alphabet rank) : R.Target rank := by
  apply (term_strategy _ A _ _).mpr
  refine ⟨_,K.scope R,(check_iff A).mp ⟨⟨fun _ => A.base,?_⟩,
    fun θ => (K.exact_test R θ).mp⟩⟩
  rw [K.exact_test,K.pack_test,K.eq_iff]
  exact fun _ _ => rfl

end Branch
end JCA.Partition

namespace JCA.Partition.Instance
variable {S : Type} {rank : S → Nat}

/-- Complete classification for this family of symbol-free implications. -/
theorem classify (A : Alphabet rank) (R : Instance) :
    R.Target rank ↔ R.Feasible ∨ (∃ g, 2 ≤ rank g) := by
  constructor
  · intro h
    by_cases b : ∃ g, 2 ≤ rank g
    · exact .inr b
    · have mono : Monadic rank := fun g => Nat.le_of_not_gt fun lt => b ⟨g,lt⟩
      exact .inl (R.reduction A mono |>.mp h)
  · rintro (feasible | ⟨g,h⟩)
    · exact forward A feasible
    · exact (Branch.mk A.base g h).always R A

end JCA.Partition.Instance
