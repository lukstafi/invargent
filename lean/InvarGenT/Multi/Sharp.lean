import InvarGenT.Multi.Blocker
import InvarGenT.Multi.Chain

namespace InvarGenT.Lattice.Multi.Chain

theorem exclusive {v : Point plain} {i j : Nat}
    (hi : Trigger v i) (hj : Trigger v j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact (hj.2 _ lt hi.1).elim
  · exact eq
  · exact (hi.2 _ gt hj.1).elim

private theorem triggers (vs : List (Point plain)) :
    ∃ ks : List Nat, ks.length ≤ vs.length ∧ ∀ v ∈ vs, ∀ i, Trigger v i → i ∈ ks := by
  induction vs with
  | nil => exact ⟨[],by simp⟩
  | cons v vs ih =>
    obtain ⟨ks,bound,all⟩ := ih
    by_cases h : ∃ i, Trigger v i
    · obtain ⟨i,yes⟩ := h
      refine ⟨i::ks,Nat.succ_le_succ bound,fun w m j t => ?_⟩
      rcases List.mem_cons.mp m with rfl | tail
      · exact List.mem_cons.mpr (.inl (exclusive t yes))
      · exact List.mem_cons_of_mem _ (all _ tail _ t)
    · refine ⟨ks,Nat.le_succ_of_le bound,fun w m j t => ?_⟩
      rcases List.mem_cons.mp m with rfl | tail
      · exact (h ⟨_,t⟩).elim
      · exact all _ tail _ t

theorem missed (n : Nat) (vs : List (Point plain)) (few : vs.length ≤ n) :
    ∃ i ≤ n, ∀ v ∈ vs, ¬ Trigger v i := by
  obtain ⟨ks,bound,all⟩ := triggers vs
  have gap : ¬∀ i ∈ List.range (n+1), i ∈ ks := by
    intro cover
    have lt := nodup_size List.nodup_range cover
    rw [List.length_range] at lt
    omega
  obtain ⟨i,h⟩ := Classical.not_forall.mp gap
  obtain ⟨m,no⟩ := Classical.not_imp.mp h
  exact ⟨i,Nat.le_of_lt_succ (List.mem_range.mp m), fun v mv t => no (all _ mv _ t)⟩

/-- Set all hidden bits before the missing step, leave all later bits
    false. The witness is constant, hence valid at empty scope. -/
def stop (gap : Nat) : Terms plain := fun x => if x < out gap then .top else .bot

theorem proper {n : Nat} {vs : List (Point plain)} (few : vs.length ≤ n) :
    ∃ t, (path n).Scoped t ∧ ∀ v ∈ vs, (path n).passes t v := by
  obtain ⟨gap,le,missing⟩ := missed n vs few
  refine ⟨stop gap,?_,fun v m e me => ?_⟩
  · intro x _ y mem
    by_cases h : x < out gap <;> simp [stop,h,Tree.reads] at mem
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp me
  have ok := Nat.le_of_lt_succ (List.mem_range.mp mi)
  apply (step_iff v ok _).mpr
  intro trg prior
  have ne : i ≠ gap := fun eq => missing v m (eq ▸ trg)
  have before : i < gap := by
    rcases prior with h | h
    · omega
    · have lt : out (i-1) < out gap := by
        apply Classical.byContradiction
        intro h'
        simp [stop,h',Point.val,Tree.eval,Point.atBit,boolDL] at h
      unfold out at lt
      omega
  have lt : out i < out gap := by unfold out; omega
  exact ⟨by omega,by simp [stop,lt,Point.val,Tree.eval,Point.atBit,boolDL]⟩

private theorem cells_le (n : Nat) : (path n).cells.length ≤ n := by
  apply Nat.le_trans (path n).scope_bound
  have count : (path n).active.length ≤ n := by
    apply Nat.le_trans (unique_length _)
    apply Nat.le_trans (List.length_filter_le ..)
    simp [path]
  have one (x : Name) : plain.worlds.length * 2^((path n).visible x).length = 1 := rfl
  simp only [one,List.map_const',List.sum_replicate_nat,Nat.mul_one]
  exact count

/-- The general M+1 upper bound is sharp for every M. There is only
    one cell per output in this family. Both Horn directions apply. -/
theorem sharp (n : Nat) :
    (path n).cells.length = n ∧
    (∃ vs, vs.length = n+1 ∧ (path n).Blocker vs) ∧
    ∀ us, (path n).Blocker us → n+1 ≤ us.length := by
  have lower (us : List (Point plain)) (bad : (path n).Blocker us) : n+1 ≤ us.length := by
    apply Nat.le_of_not_lt
    intro lt
    exact bad.2 (proper (Nat.le_of_lt_succ lt))
  obtain ⟨vs,len,bad⟩ := (path n).small_blocker (horn n).1 (impossible n .finiteJoins)
  have := lower vs bad
  have := cells_le n
  exact ⟨by omega,⟨vs,by omega,bad⟩,lower⟩

end InvarGenT.Lattice.Multi.Chain
