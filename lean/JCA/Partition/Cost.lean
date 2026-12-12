import JCA.Partition.Branching

namespace JCA.Partition.Instance
open Pattern
variable {S : Type} {rank : S → Nat} (R : Instance)

/-- Keep the prefix and conclusion. Allow an arbitrary premise, even
    one that mentions symbols of the signature. -/
def Possible (E : Constraint rank R.Var) :=
  HasPrefixAnswer R.U (fun _ : Unit => E) (fun _ => R.C rank)

def Minimum (rank : S → Nat) (n : Nat) :=
  (∃ E : Constraint rank R.Var, E.length = n ∧ R.Possible E) ∧
    ∀ E : Constraint rank R.Var, R.Possible E → n ≤ E.length

theorem self_test (A : Alphabet rank) : R.Possible (R.C rank) := by
  classical
  let B : R.Var → Pattern rank R.Var := fun v =>
    if R.U v then hole v else lift A.base
  apply (term_strategy _ A _ _).mpr
  refine ⟨B,⟨fun v h => if_pos h,?_⟩,(check_iff A).mp ⟨⟨fun _ => A.base,?_⟩,
    fun _ h => h⟩⟩
  · intro v late x occ
    simp [B,late] at occ
  · simp [Holds,C,conclusion,Eqn.map,sub,B,h,eval]

/-- The generated premise is shortest whenever it succeeds. Removing
    even one of its equations rules out *all* term strategies. -/
theorem monadic_cost (A : Alphabet rank) (mono : Monadic rank) :
    R.Minimum rank (R.groups * R.capacity) := by
  refine ⟨⟨R.C rank,(R.size rank).2.2,R.self_test A⟩,?_⟩
  intro E possible
  obtain ⟨W⟩ := witness_of_answer (R := R) A possible
  exact W.cost A mono

theorem shorter_fails (A : Alphabet rank) (mono : Monadic rank)
    (E : Constraint rank R.Var) (short : E.length < (R.D rank).length) :
    ¬ R.Possible E := by
  rw [(R.size rank).2.1] at short
  exact fun h => Nat.not_le_of_gt short ((R.monadic_cost A mono).2 _ h)

theorem nonempty (A : Alphabet rank) (pos : 0 < R.groups * R.capacity)
    (E : Constraint rank R.Var) (possible : R.Possible E) : 1 ≤ E.length := by
  cases E with
  | cons => exact Nat.le_add_left 1 _
  | nil =>
    obtain ⟨W⟩ := witness_of_answer (R := R) A possible
    have fixed (x) : W.μ x = hole x := by
      have ok : Unifies (([] : Constraint rank R.Var).map (Eqn.map W.B)) (hole (rank := rank)) :=
        fun _ mem => by cases mem
      have eq := W.run.factors ok x
      rwa [sub_id] at eq
    rw [← R.counts.2.2.2] at pos
    let s := R.steps[0]'pos
    have eq := W.equal_inputs s.row s.pos.succ
    rw [fixed,fixed] at eq
    have same := (R.h_inj (Pattern.hole.inj eq)).2
    have bad := congrArg Fin.val same
    simp at bad

/-- In a branching signature one of the original equations suffices.
    A single packed equality pins all mB input equalities. -/
theorem branching_cost (A : Alphabet rank) (K : Branch rank)
    (pos : 0 < R.groups * R.capacity) : R.Minimum rank 1 := by
  refine ⟨?_,R.nonempty A pos⟩
  rw [← R.counts.2.2.1] at pos
  let t := R.tokens[0]'pos
  refine ⟨[R.premise rank t],rfl,(term_strategy _ A _ _).mpr ?_⟩
  refine ⟨_,K.scope R,(check_iff A).mp ⟨⟨fun _ => A.base,?_⟩,?_⟩⟩
  · intro e mem
    obtain rfl := List.mem_singleton.mp mem
    apply (K.every_test R t _).mpr
    rw [K.pack_test,K.eq_iff]
    exact fun _ _ => rfl
  · intro θ premise
    exact (K.every_test R t θ).mp (premise _ (.head _))

theorem empty_cost (A : Alphabet rank) (none : R.groups * R.capacity = 0) :
    R.Minimum rank 0 := by
  exact ⟨⟨R.C rank,(R.size rank).2.2.trans none,R.self_test A⟩,fun _ _ => Nat.zero_le _⟩

end JCA.Partition.Instance
