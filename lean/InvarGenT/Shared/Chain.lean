import «thesis-review-35»

namespace InvarGenT.Runtime.Shared.Chain
open OpeningClosure

/-- A positive probe in `chain m` is enabled exactly once its immediate
    predecessor has been licensed. -/
theorem chain_enabled_iff (m : Nat) (seen : List Nat) {i : Nat}
    (pos : 0 < i) (bound : i ≤ m) :
    (chain m).enabled seen i ↔ i - 1 ∈ seen := by
  constructor
  · intro en
    apply Classical.byContradiction
    intro missing
    have poss : (chain m).possible seen i := by
      refine ⟨bound, ?_⟩
      intro j hj eq
      apply missing
      have hji : j = i - 1 := by omega
      exact hji ▸ hj
    have adm := en i poss
    change i = 0 ∨ i ≠ i at adm
    omega
  · intro mem r poss
    have ne : r ≠ (i - 1) + 1 := poss.2 (i - 1) mem
    change i = 0 ∨ r ≠ i
    omega

/-- In any legal trace of `chain m` over an arbitrary pool, every licensed
    probe up to `m` has index strictly below the step count. -/
theorem chain_trace_bound {m : Nat} {pool : List Nat} {n : Nat} {seen : List Nat}
    (history : Trace (chain m) pool n seen) :
    ∀ i ∈ seen, i ≤ m → i < n := by
  induction history with
  | start =>
    intro i hi
    cases hi
  | @step k prior batch _ used _ ih =>
    intro i hi bound
    rcases List.mem_append.mp hi with fresh | old
    · by_cases iz : i = 0
      · omega
      · have predMem : i - 1 ∈ prior :=
          (chain_enabled_iff m prior (by omega) bound).mp (used i fresh).2
        have predLt : i - 1 < k := ih (i - 1) predMem (by omega)
        omega
    · have oldLt : i < k := ih i old bound
      omega

/-- Any closed set for `chain m` over a pool containing `0..m-1` must
    contain every probe below `m`. -/
theorem chain_closed_contains {m : Nat} {pool seen : List Nat}
    (cover : ∀ i < m, i ∈ pool) (closed : Closed (chain m) pool seen) :
    ∀ i < m, i ∈ seen := by
  intro i
  induction i with
  | zero =>
    intro hm
    exact closed 0 (cover 0 hm) (fun _ _ => Or.inl rfl)
  | succ k ih =>
    intro hk
    have prev : k ∈ seen := ih (by omega)
    have en : (chain m).enabled seen (k + 1) :=
      (chain_enabled_iff m seen (by omega) (by omega)).mpr prev
    exact closed (k + 1) (cover (k + 1) hk) en

/-- At any closed state of `chain m` over a pool containing `0..m-1`,
    zero is the sole remaining possible payload. -/
theorem chain_closed_possible {m : Nat} {pool seen : List Nat}
    (cover : ∀ i < m, i ∈ pool) (closed : Closed (chain m) pool seen) (r : Nat) :
    (chain m).possible seen r ↔ r = 0 := by
  constructor
  · intro poss
    by_cases rz : r = 0
    · exact rz
    · have hr : r ≤ m := poss.1
      have mem : r - 1 ∈ seen := chain_closed_contains cover closed (r - 1) (by omega)
      have ne : r ≠ (r - 1) + 1 := poss.2 (r - 1) mem
      omega
  · rintro rfl
    refine ⟨Nat.zero_le m, ?_⟩
    intro i _
    change 0 ≠ i + 1
    omega

/-- Every legal trace reaching closure on `chain m` takes at least `m`
    `Trace.step` rounds, regardless of simultaneous batches, duplicates,
    stuttering rounds, or pool order. -/
theorem chain_trace_lower_bound {m : Nat} {pool : List Nat} {n : Nat} {seen : List Nat}
    (cover : ∀ i < m, i ∈ pool) (history : Trace (chain m) pool n seen)
    (closed : Closed (chain m) pool seen) : m ≤ n := by
  cases m with
  | zero => exact Nat.zero_le n
  | succ k =>
    have lastMem : k ∈ seen := chain_closed_contains cover closed k (Nat.lt_succ_self k)
    have lastLt : k < n := chain_trace_bound history k lastMem (Nat.le_succ k)
    omega

/-- Pool membership is all `Trace` reads from its pool parameter. -/
theorem trace_pool_sub {I R : Type} {a : Rules I R} {pool₁ pool₂ : List I}
    {n : Nat} {seen : List I} (sub : ∀ i ∈ pool₁, i ∈ pool₂)
    (history : Trace a pool₁ n seen) : Trace a pool₂ n seen := by
  induction history with
  | start => exact .start
  | step _ used more ih =>
    exact .step ih (fun i hi => ⟨sub i (used i hi).1, (used i hi).2⟩) more

theorem trace_pool_equiv {I R : Type} {a : Rules I R} {pool₁ pool₂ : List I}
    {n : Nat} {seen : List I} (eqv : ∀ i, i ∈ pool₁ ↔ i ∈ pool₂) :
    Trace a pool₁ n seen ↔ Trace a pool₂ n seen :=
  ⟨trace_pool_sub (fun i hi => (eqv i).mp hi), trace_pool_sub (fun i hi => (eqv i).mpr hi)⟩

theorem closed_pool_equiv {I R : Type} {a : Rules I R} {pool₁ pool₂ seen : List I}
    (eqv : ∀ i, i ∈ pool₁ ↔ i ∈ pool₂) :
    Closed a pool₁ seen ↔ Closed a pool₂ seen :=
  ⟨fun h i hi en => h i ((eqv i).mpr hi) en, fun h i hi en => h i ((eqv i).mp hi) en⟩

/-- Sharpness for every pool whose elements are exactly `{0, ..., m - 1}`:
    some closed trace finishes in `m` rounds (by `finite_admission` and pool
    transport), and no closed trace finishes in fewer than `m` rounds. -/
theorem chain_sharp (m : Nat) {pool : List Nat} (exact : ∀ i, i ∈ pool ↔ i < m) :
    (∃ final, Trace (chain m) pool m final ∧ Closed (chain m) pool final) ∧
    (∀ n seen, Trace (chain m) pool n seen → Closed (chain m) pool seen → m ≤ n) := by
  have eqv : ∀ i, i ∈ List.range m ↔ i ∈ pool := by
    intro i
    rw [List.mem_range, exact i]
  constructor
  · obtain ⟨steps, final, bound, tr, cl⟩ := finite_admission (chain m) (List.range m)
    rw [List.length_range] at bound
    have lb : m ≤ steps :=
      chain_trace_lower_bound (fun i hi => List.mem_range.mpr hi) tr cl
    have hEq : steps = m := Nat.le_antisymm bound lb
    subst hEq
    exact ⟨final, (trace_pool_equiv eqv).mp tr, (closed_pool_equiv eqv).mp cl⟩
  · intro n seen tr cl
    exact chain_trace_lower_bound (fun i hi => (exact i).mpr hi) tr cl

/-! ### Concrete small-`m` examples and negative controls -/

theorem zero_closed_at_start :
    Trace (chain 0) [] 0 [] ∧ Closed (chain 0) [] [] :=
  ⟨.start, fun _ hi _ => by cases hi⟩

theorem one_open_at_start : ¬ Closed (chain 1) [0] [] := by
  intro cl
  have mem := cl 0 (by simp) (fun _ _ => Or.inl rfl)
  cases mem

theorem one_closed_with_duplicate :
    Trace (chain 1) [0] 1 [0, 0] ∧ Closed (chain 1) [0] [0, 0] := by
  have tr : Trace (chain 1) [0] 1 ([0, 0] ++ []) :=
    .step .start (by intro i hi; simp at hi; subst hi; exact ⟨by simp, fun _ _ => Or.inl rfl⟩)
      (by decide)
  refine ⟨by simpa using tr, ?_⟩
  intro i hi _
  simp at hi ⊢
  exact hi

/-- A noncanonical 4-step trace for `chain 3` combining simultaneous entries,
    in-batch duplicates, and a stuttering round `[0]` that adds no new probe. -/
theorem three_noncanonical_trace :
    let seen := [2, 0, 1] ++ ([1, 0, 1] ++ ([0] ++ ([0, 0] ++ [])))
    Trace (chain 3) (List.range 3) 4 seen ∧ Closed (chain 3) (List.range 3) seen := by
  have en0 : ∀ s, (chain 3).enabled s 0 := fun _ _ _ => Or.inl rfl
  have t1 : Trace (chain 3) (List.range 3) 1 ([0, 0] ++ []) :=
    .step .start (by intro i hi; simp at hi; subst hi; exact ⟨by simp, en0 _⟩) (by decide)
  have t2 : Trace (chain 3) (List.range 3) 2 ([0] ++ ([0, 0] ++ [])) :=
    .step t1 (by intro i hi; simp at hi; subst hi; exact ⟨by simp, en0 _⟩) (by decide)
  have en1 : (chain 3).enabled ([0] ++ ([0, 0] ++ [])) 1 :=
    (chain_enabled_iff 3 _ (by omega) (by omega)).mpr (by simp)
  have t3 : Trace (chain 3) (List.range 3) 3 ([1, 0, 1] ++ ([0] ++ ([0, 0] ++ []))) :=
    .step t2 (by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨by simp, en1⟩
      · exact ⟨by simp, en0 _⟩
      · exact ⟨by simp, en1⟩) (by decide)
  have en1' : (chain 3).enabled ([1, 0, 1] ++ ([0] ++ ([0, 0] ++ []))) 1 :=
    (chain_enabled_iff 3 _ (by omega) (by omega)).mpr (by simp)
  have en2 : (chain 3).enabled ([1, 0, 1] ++ ([0] ++ ([0, 0] ++ []))) 2 :=
    (chain_enabled_iff 3 _ (by omega) (by omega)).mpr (by simp)
  have t4 : Trace (chain 3) (List.range 3) 4
      ([2, 0, 1] ++ ([1, 0, 1] ++ ([0] ++ ([0, 0] ++ [])))) :=
    .step t3 (by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨by simp, en2⟩
      · exact ⟨by simp, en0 _⟩
      · exact ⟨by simp, en1'⟩) (by decide)
  refine ⟨t4, ?_⟩
  intro i hi _
  rw [List.mem_range] at hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

/-- Adding an irrelevant probe `5 > 3` to a reordered pool does not reduce
    the 3-round lower bound, and a 3-round closed trace still exists (pairing
    `5` with `0` in round 1). -/
theorem three_padded_pool :
    (∃ final, Trace (chain 3) [5, 2, 0, 1] 3 final ∧ Closed (chain 3) [5, 2, 0, 1] final ∧
      ∀ r, (chain 3).possible final r ↔ r = 0) ∧
    (∀ n seen, Trace (chain 3) [5, 2, 0, 1] n seen → Closed (chain 3) [5, 2, 0, 1] seen → 3 ≤ n) := by
  have cover : ∀ i < 3, i ∈ ([5, 2, 0, 1] : List Nat) := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  constructor
  · have en5 : (chain 3).enabled [] 5 := by
      intro r poss
      change 5 = 0 ∨ r ≠ 5
      have : r ≤ 3 := poss.1
      omega
    have t1 : Trace (chain 3) [5, 2, 0, 1] 1 ([5, 0] ++ []) :=
      .step .start (by
        intro i hi
        simp at hi
        rcases hi with rfl | rfl
        · exact ⟨by simp, en5⟩
        · exact ⟨by simp, fun _ _ => Or.inl rfl⟩) (by decide)
    have t2 : Trace (chain 3) [5, 2, 0, 1] 2 ([1] ++ ([5, 0] ++ [])) :=
      .step t1 (by
        intro i hi
        simp at hi
        subst hi
        exact ⟨by simp, (chain_enabled_iff 3 _ (by omega) (by omega)).mpr (by simp)⟩) (by decide)
    have t3 : Trace (chain 3) [5, 2, 0, 1] 3 ([2] ++ ([1] ++ ([5, 0] ++ []))) :=
      .step t2 (by
        intro i hi
        simp at hi
        subst hi
        exact ⟨by simp, (chain_enabled_iff 3 _ (by omega) (by omega)).mpr (by simp)⟩) (by decide)
    have cl : Closed (chain 3) [5, 2, 0, 1] ([2] ++ ([1] ++ ([5, 0] ++ []))) := by
      intro i hi _
      simp at hi ⊢
      omega
    exact ⟨_, t3, cl, chain_closed_possible cover cl⟩
  · intro n seen tr cl
    exact chain_trace_lower_bound cover tr cl

/-- Negative control: `[0, 1]` cannot be admitted in round 1 for `chain 2`
    because result `1` is still possible before probe `0` is added. -/
theorem two_rejects_simultaneous_01 :
    ¬ (∀ i ∈ ([0, 1] : List Nat), i ∈ List.range 2 ∧ (chain 2).enabled [] i) := by
  intro ok
  have en1 : (chain 2).enabled [] 1 := (ok 1 (by simp)).2
  have mem : 0 ∈ ([] : List Nat) := (chain_enabled_iff 2 [] (by omega) (by omega)).mp en1
  cases mem

/-- Negative control: no proper canonical prefix is closed. -/
theorem proper_prefix_not_closed {m p : Nat} (lt : p < m) :
    ¬ Closed (chain m) (List.range m) (List.range p) := by
  intro cl
  have mem : p ∈ List.range p :=
    chain_closed_contains (fun i hi => List.mem_range.mpr hi) cl p lt
  rw [List.mem_range] at mem
  omega

/-- Negative control showing the role of `Trace.start` (`seen = []`):
    preloading probe `0` enables probe `1` immediately. -/
theorem preloaded_zero_enables_one {m : Nat} (hm : 1 ≤ m) :
    (chain m).enabled [0] 1 :=
  (chain_enabled_iff m [0] (by omega) hm).mpr (by simp)

/-- Negative control: omitting probe `0` from the pool leaves `[]` closed in
    zero rounds while failing to rule out payload `1`. -/
theorem missing_seed_closed_at_zero :
    Trace (chain 3) [1, 2] 0 [] ∧ Closed (chain 3) [1, 2] [] ∧ (chain 3).possible [] 1 := by
  refine ⟨.start, ?_, ⟨by change 1 ≤ 3; omega, by simp⟩⟩
  intro i hi en
  simp at hi
  rcases hi with rfl | rfl
  · have := (chain_enabled_iff 3 [] (by omega) (by omega)).mp en
    cases this
  · have := (chain_enabled_iff 3 [] (by omega) (by omega)).mp en
    cases this

/-- Relaxing `Trace.step` so a batch checks admission against `batch ++ seen`
    (self-licensing circular admission) collapses `chain m` to a single round
    for every `m ≥ 1`. -/
inductive SelfLicensed (a : Rules I R) (pool : List I) : Nat → List I → Prop
  | start : SelfLicensed a pool 0 []
  | step {n seen batch} (previous : SelfLicensed a pool n seen)
      (used : ∀ i ∈ batch, i ∈ pool ∧ a.enabled (batch ++ seen) i) (more : batch ≠ []) :
      SelfLicensed a pool (n + 1) (batch ++ seen)

theorem circular_closes_in_one {m : Nat} (pos : 1 ≤ m) :
    SelfLicensed (chain m) (List.range m) 1 (List.range m) ∧
    Closed (chain m) (List.range m) (List.range m) := by
  have nonempty : List.range m ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [List.length_range, List.length_nil] at this
    omega
  have step1 : SelfLicensed (chain m) (List.range m) 1 (List.range m ++ []) :=
    .step .start (by
      intro i hi
      refine ⟨hi, ?_⟩
      intro r poss
      have rz : r = 0 := (chain_final m r).mp (by simpa using poss)
      subst rz
      change i = 0 ∨ 0 ≠ i
      omega) nonempty
  exact ⟨by simpa using step1, fun _ hi _ => hi⟩

end InvarGenT.Runtime.Shared.Chain
