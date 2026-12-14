import «thesis-review-39»
import InvarGenT.Linear.Period
import InvarGenT.Lattice.Evaluate
import InvarGenT.Multi.Size

namespace InvarGenT.Runtime.Shared.AffineMenu
open AllRecursiveTypings InvarGenT.Indexed InvarGenT.Linear InvarGenT.Linear.Presburger
open InvarGenT.Lattice InvarGenT.Lattice.Multi

/-! ### Bit-vector enumeration counts -/

theorem vectors_length (d : Nat) : (vectors d).length = 2 ^ d := by
  simp [vectors]

theorem vectors_nodup (d : Nat) : (vectors d).Nodup := by
  rw [vectors, List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hlt eq
  simp only [List.getElem_ofFn] at eq
  have hFin := congrArg BitVec.toFin eq
  simp only [BitVec.toFin_ofFin] at hFin
  have hVal := congrArg Fin.val hFin
  simp only at hVal
  omega

/-! ### Cleared model of the written dimension-`d` hinge scheme -/

/-- Admission predicate of the dimension-`d` hinge scheme after clearing the
    observation denominator `q > 0` (`n = N/q`, `f = F/q`, `s_i = s(i)/q`)
    and the proposal denominator `D > 0` (`k = K/(Dq)`, `j_i = J_i/(Dq)`). -/
def AdmitsCleared (d : Nat) (q N F D : Int) (s : Val) (K : Int) (J : Fin d → Int) : Prop :=
  0 < q ∧ 0 < D ∧ 0 ≤ K ∧ K ≤ D * N ∧ (K ≤ 0 ∨ q ≤ F) ∧
  ∀ i : Fin d, J i = max 0 (K + D * s i.val)

/-- Package postcondition of the dimension-`d` hinge scheme in the same cleared
    coordinates (`r = R/q`). -/
def PostCleared (d : Nat) (q N F R D : Int) (K : Int) (J : Fin d → Int) : Prop :=
  0 ≤ R ∧ R ≤ F ∧
  (K + D * R ≤ D * N ∨ D * N + 2 * D * q ≤ K + D * R) ∧
  ∀ i : Fin d, D * R ≤ J i + 2 * D * q

/-- At `f = r = 1` (`F = R = q`), `n ≥ 2` (`2*q ≤ N`), and offsets in `[-2n, 0]`,
    the ordinary opening `(k, j) = (0, 0)` is admitted and permits `r = 1`. -/
theorem initial_permits_guard (d : Nat) {q N : Int} {s : Val}
    (hq : 0 < q) (hN : 2 * q ≤ N) (hs : ∀ i : Fin d, -(2 * N) ≤ s i.val ∧ s i.val ≤ 0) :
    AdmitsCleared d q N q 1 s 0 (fun _ => 0) ∧
    PostCleared d q N q q 1 0 (fun _ => 0) := by
  refine ⟨⟨hq, by omega, by omega, by omega, Or.inl (by omega), ?_⟩,
          ⟨by omega, by omega, Or.inl (by omega), fun _ => by dsimp only; omega⟩⟩
  intro i
  have hi := (hs i).2
  dsimp only
  omega

/-- Exact characterization of admitted refutations of `r = 1` at `f = 1`, `n ≥ 2`:
    `n - 1 < k ≤ n` and `j_i = max(0, k + s_i)` for every `i < d`. -/
theorem refutes_iff (d : Nat) {q N D K : Int} {s : Val} {J : Fin d → Int}
    (hq : 0 < q) (hD : 0 < D) (hN : 2 * q ≤ N) :
    (AdmitsCleared d q N q D s K J ∧ ¬ PostCleared d q N q q D K J) ↔
      D * (N - q) < K ∧ K ≤ D * N ∧ ∀ i : Fin d, J i = max 0 (K + D * s i.val) := by
  have hDq : 0 < D * q := Int.mul_pos hD hq
  have hDNq : D * q ≤ D * (N - q) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  constructor
  · rintro ⟨⟨_, _, _, hKmax, _, hJ⟩, hNotPost⟩
    refine ⟨?_, hKmax, hJ⟩
    apply Classical.byContradiction
    intro hNotGt
    apply hNotPost
    refine ⟨by omega, by omega, Or.inl ?_, ?_⟩
    · rw [Int.mul_sub] at hNotGt
      omega
    · intro i
      have hJi : 0 ≤ J i := by rw [hJ i]; omega
      have h2Dq : 2 * D * q = 2 * (D * q) := Int.mul_assoc 2 D q
      omega
  · rintro ⟨hKlo, hKmax, hJ⟩
    have hKnonneg : 0 ≤ K := by omega
    refine ⟨⟨hq, hD, hKnonneg, hKmax, Or.inr (by omega), hJ⟩, ?_⟩
    intro ⟨_, _, hDisj, _⟩
    rw [Int.mul_sub] at hKlo
    have h2Dq : 2 * D * q = 2 * (D * q) := Int.mul_assoc 2 D q
    rcases hDisj with hLo | hHi <;> omega

/-- A cleared affine proposal for dimension `d`. Its key function `key` may be
    arbitrary; only its `d` hinge coordinates are required to be affine rows
    (which may depend on both offsets `0..d-1` and fixed observations `≥ d`). -/
structure Proposal (d : Nat) where
  den : Int
  den_pos : 0 < den
  key : Val → Int
  hinge : Fin d → Row

/-- Refutation at integer width `n` (`q = 1`) and integer valuation `ρ`. -/
def Proposal.refutes {d : Nat} (p : Proposal d) (n : Int) (ρ : Val) : Prop :=
  AdmitsCleared d 1 n 1 p.den ρ (p.key ρ) (fun i => (p.hinge i).eval ρ) ∧
  ¬ PostCleared d 1 n 1 1 p.den (p.key ρ) (fun i => (p.hinge i).eval ρ)

theorem Proposal.refutes_iff {d : Nat} (p : Proposal d) {n : Int} (hn : 2 ≤ n) (ρ : Val) :
    p.refutes n ρ ↔
      p.den * (n - 1) < p.key ρ ∧ p.key ρ ≤ p.den * n ∧
      ∀ i : Fin d, (p.hinge i).eval ρ = max 0 (p.key ρ + p.den * ρ i.val) :=
  AffineMenu.refutes_iff d (q := 1) (N := n) (D := p.den) (by omega) p.den_pos (by omega)

/-! ### Fixed non-offset observations and zero-row characterization -/

/-- Zero out the offset coordinates `0..d-1`, keeping fixed non-offset
    observations `ρ0 x` on all names `x ≥ d`. -/
def baseVal (d : Nat) (ρ0 : Val) : Val :=
  fun x => if x < d then 0 else ρ0 x

/-- A row is identically zero on offset coordinates `0..d-1` at fixed base `ρ0`
    iff it vanishes at `baseVal d ρ0` and has zero `Presburger.slope` on every
    offset coordinate `0..d-1`. -/
def rowZeroOn (d : Nat) (ρ0 : Val) (r : Row) : Prop :=
  r.eval (baseVal d ρ0) = 0 ∧ ∀ i < d, slope i r = 0

instance (d : Nat) (ρ0 : Val) (r : Row) : Decidable (rowZeroOn d ρ0 r) := by
  unfold rowZeroOn
  infer_instance

private theorem eval_eq_of_zero_slopes (k : Nat) (r : Row) (ρ₁ ρ₂ : Val)
    (hZero : ∀ i < k, slope i r = 0) (hAgree : ∀ x ≥ k, ρ₁ x = ρ₂ x) :
    r.eval ρ₁ = r.eval ρ₂ := by
  induction k generalizing ρ₁ with
  | zero =>
    have hFun : ρ₁ = ρ₂ := funext fun x => hAgree x (Nat.zero_le x)
    rw [hFun]
  | succ k ih =>
    have hStep : r.eval ρ₁ = r.eval (assign ρ₁ k (ρ₂ k)) := by
      have hSame : assign ρ₁ k (ρ₁ k) = ρ₁ := by
        funext x; unfold assign; split <;> simp_all
      have hd := Presburger.diff ρ₁ k (ρ₁ k) (ρ₂ k) r
      rw [hSame, hZero k (Nat.lt_succ_self k)] at hd
      omega
    rw [hStep]
    apply ih (assign ρ₁ k (ρ₂ k)) (fun i hi => hZero i (Nat.lt_succ_of_lt hi))
    intro x hx
    unfold assign
    by_cases hxk : x = k
    · simp [hxk]
    · simp [hxk, hAgree x (by omega)]

theorem row_zero_on_offsets_iff (d : Nat) (ρ0 : Val) (r : Row) :
    rowZeroOn d ρ0 r ↔ ∀ ρ, (∀ x ≥ d, ρ x = ρ0 x) → r.eval ρ = 0 := by
  constructor
  · rintro ⟨hBase, hSlopes⟩ ρ hAgree
    rw [eval_eq_of_zero_slopes d r ρ (baseVal d ρ0) hSlopes]
    · exact hBase
    · intro x hx
      simp [baseVal, Nat.not_lt.mpr hx, hAgree x hx]
  · intro hAll
    have hBase : r.eval (baseVal d ρ0) = 0 :=
      hAll (baseVal d ρ0) (fun x hx => by simp [baseVal, Nat.not_lt.mpr hx])
    refine ⟨hBase, ?_⟩
    intro i hi
    have hUnit : r.eval (assign (baseVal d ρ0) i 1) = 0 := by
      apply hAll
      intro x hx
      have hne : x ≠ i := by omega
      simp [assign, hne, baseVal, Nat.not_lt.mpr hx]
    have hZero : assign (baseVal d ρ0) i 0 = baseVal d ρ0 := by
      funext x
      unfold assign baseVal
      by_cases hxi : x = i
      · subst hxi; simp [hi]
      · simp [hxi]
    have hd := Presburger.diff (baseVal d ρ0) i 1 0 r
    rw [hUnit, hZero, hBase] at hd
    omega

/-! ### Constructive coordinate-choice grid lemma -/

private theorem find_root_eq {ρ : Val} {k : Nat} {r : Row} (hSlope : slope k r ≠ 0)
    {xs : List Int} {z w : Int}
    (hz : r.eval (assign ρ k z) = 0)
    (hFind : xs.find? (fun y => decide (r.eval (assign ρ k y) = 0)) = some w) :
    z = w := by
  have hw : r.eval (assign ρ k w) = 0 := by
    have := List.find?_some hFind
    simpa using this
  rw [Presburger.separate] at hz hw
  exact AllRecursiveTypings.affine_fibre hSlope hz hw

/-- Choosing one coordinate at a time avoids all roots of fewer than `L`
    nonzero affine rows over any product of duplicate-free `L`-element lists,
    holding fixed non-offset observations `ρ0` on names `≥ d`. -/
theorem avoid_nonzero_rows (d L : Nat) (ρ0 : Val) (axes : Nat → List Int)
    (rows : List Row) (hFew : rows.length < L) :
    ∀ k ≤ d, (∀ i < k, (axes i).Nodup ∧ (axes i).length = L) →
      ∃ ρ : Val,
        (∀ i < k, ρ i ∈ axes i) ∧
        (∀ x ≥ k, ρ x = baseVal d ρ0 x) ∧
        ∀ r ∈ rows, (r.eval (baseVal d ρ0) ≠ 0 ∨ ∃ j < k, slope j r ≠ 0) → r.eval ρ ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro _ _
    refine ⟨baseVal d ρ0, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl, ?_⟩
    intro r _ hNonzero
    rcases hNonzero with hBase | ⟨_, hj, _⟩
    · exact hBase
    · exact (Nat.not_lt_zero _ hj).elim
  | succ k ih =>
    intro hkd hAxes
    obtain ⟨ρ, hMem, hRest, hAvoid⟩ :=
      ih (Nat.le_of_succ_le hkd) (fun i hi => hAxes i (Nat.lt_succ_of_lt hi))
    obtain ⟨hNodup, hLen⟩ := hAxes k (Nat.lt_succ_self k)
    let forb : List Int := rows.filterMap fun r =>
      if slope k r ≠ 0 then
        (axes k).find? fun y => decide (r.eval (assign ρ k y) = 0)
      else none
    have hForbLen : forb.length ≤ rows.length := List.length_filterMap_le _ _
    have hExists : ∃ z ∈ axes k, z ∉ forb := by
      apply Classical.byContradiction
      intro hNone
      have hIncl : ∀ z ∈ axes k, z ∈ forb := fun z hz =>
        Classical.byContradiction fun hNot => hNone ⟨z, hz, hNot⟩
      have hLe : (axes k).length ≤ forb.length := nodup_size hNodup hIncl
      omega
    obtain ⟨z, hzMem, hzNotForb⟩ := hExists
    refine ⟨assign ρ k z, ?_, ?_, ?_⟩
    · intro i hi
      unfold assign
      by_cases hik : i = k
      · subst hik; simpa using hzMem
      · simp [hik, hMem i (by omega)]
    · intro x hx
      have hne : x ≠ k := by omega
      simp [assign, hne, hRest x (by omega)]
    · intro r hr hNonzero
      by_cases hSlope : slope k r = 0
      · have hSame : r.eval (assign ρ k z) = r.eval ρ := by
          have hSelf : assign ρ k (ρ k) = ρ := by
            funext x; unfold assign; split <;> simp_all
          have hd := Presburger.diff ρ k z (ρ k) r
          rw [hSelf, hSlope] at hd
          omega
        rw [hSame]
        apply hAvoid r hr
        rcases hNonzero with hBase | ⟨j, hjk, hjs⟩
        · exact Or.inl hBase
        · by_cases hEq : j = k
          · subst hEq; exact (hjs hSlope).elim
          · exact Or.inr ⟨j, by omega, hjs⟩
      · intro hZero
        apply hzNotForb
        have hFindSome : ∃ w, (axes k).find? (fun y => decide (r.eval (assign ρ k y) = 0)) = some w := by
          cases hF : (axes k).find? (fun y => decide (r.eval (assign ρ k y) = 0)) with
          | none =>
            have hFalse := List.find?_eq_none.mp hF z hzMem
            simp [hZero] at hFalse
          | some w => exact ⟨w, rfl⟩
        obtain ⟨w, hFind⟩ := hFindSome
        have hzw : z = w := find_root_eq hSlope hZero hFind
        subst hzw
        exact List.mem_filterMap.mpr ⟨r, hr, by simp [hSlope, hFind]⟩

theorem avoid_nonzero_rows_full (d L : Nat) (ρ0 : Val) (axes : Nat → List Int)
    (hAxes : ∀ i < d, (axes i).Nodup ∧ (axes i).length = L)
    (rows : List Row) (hFew : rows.length < L)
    (hNonzero : ∀ r ∈ rows, ¬ rowZeroOn d ρ0 r) :
    ∃ ρ : Val,
      (∀ i < d, ρ i ∈ axes i) ∧
      (∀ x ≥ d, ρ x = ρ0 x) ∧
      ∀ r ∈ rows, r.eval ρ ≠ 0 := by
  obtain ⟨ρ, hMem, hRest, hAvoid⟩ := avoid_nonzero_rows d L ρ0 axes rows hFew d (Nat.le_refl d) hAxes
  refine ⟨ρ, hMem, ?_, ?_⟩
  · intro x hx
    rw [hRest x hx]
    simp [baseVal, Nat.not_lt.mpr hx]
  · intro r hr
    apply hAvoid r hr
    apply Classical.byContradiction
    intro hNot
    apply hNonzero r hr
    refine ⟨Classical.byContradiction fun hb => hNot (Or.inl hb), ?_⟩
    intro j hj
    exact Classical.byContradiction fun hs => hNot (Or.inr ⟨j, hj, hs⟩)

/-! ### Cold and hot offset axes and missing-mask lower bound -/

def coldAxis (n L : Nat) : List Int :=
  (List.range L).map fun (t : Nat) => -(n : Int) - 1 - (t : Int)

def hotAxis (L : Nat) : List Int :=
  (List.range L).map fun (t : Nat) => -(t : Int)

theorem coldAxis_length (n L : Nat) : (coldAxis n L).length = L := by
  simp [coldAxis]

theorem hotAxis_length (L : Nat) : (hotAxis L).length = L := by
  simp [hotAxis]

private theorem nodup_map_of_injective {α β : Type} {f : α → β} {xs : List α}
    (hinj : ∀ a b, f a = f b → a = b) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact hnd.imp fun hne eq => hne (hinj _ _ eq)

theorem coldAxis_nodup (n L : Nat) : (coldAxis n L).Nodup :=
  nodup_map_of_injective (fun a b eq => by omega) List.nodup_range

theorem hotAxis_nodup (L : Nat) : (hotAxis L).Nodup :=
  nodup_map_of_injective (fun a b eq => by omega) List.nodup_range

theorem coldAxis_bounds {n L : Nat} (hWidth : L + 1 ≤ n) {x : Int} (hx : x ∈ coldAxis n L) :
    -(2 * (n : Int)) ≤ x ∧ x ≤ -(n : Int) - 1 := by
  rw [coldAxis, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [List.mem_range] at ht
  omega

theorem hotAxis_bounds {n L : Nat} (hWidth : L + 1 ≤ n) {x : Int} (hx : x ∈ hotAxis L) :
    2 - (n : Int) ≤ x ∧ x ≤ 0 := by
  rw [hotAxis, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [List.mem_range] at ht
  omega

/-- Boolean mask recording which hinge rows of `p` are not identically zero
    on offset coordinates `0..d-1` at fixed base `ρ0`. -/
def proposalMask (d : Nat) (ρ0 : Val) (p : Proposal d) : BitVec d :=
  bits d fun i =>
    if h : i < d then !decide (rowZeroOn d ρ0 (p.hinge ⟨i, h⟩)) else false

theorem proposalMask_bit {d : Nat} (ρ0 : Val) (p : Proposal d) (i : Fin d) :
    (proposalMask d ρ0 p).getMsbD i.val = true ↔ ¬ rowZeroOn d ρ0 (p.hinge i) := by
  simp [proposalMask, read_bits i.isLt, i.isLt]

/-- The grid axes selected by a hot/cold pattern `b : BitVec d`. -/
def patternAxis (d n L : Nat) (b : BitVec d) (i : Nat) : List Int :=
  if b.getMsbD i then hotAxis L else coldAxis n L

theorem patternAxis_nodup_len (d n L : Nat) (b : BitVec d) (i : Nat) :
    (patternAxis d n L b i).Nodup ∧ (patternAxis d n L b i).length = L := by
  unfold patternAxis
  split
  · exact ⟨hotAxis_nodup L, hotAxis_length L⟩
  · exact ⟨coldAxis_nodup n L, coldAxis_length n L⟩

theorem patternAxis_in_domain {d n L : Nat} (hWidth : L + 1 ≤ n) (b : BitVec d)
    {i : Nat} {x : Int} (hx : x ∈ patternAxis d n L b i) :
    -(2 * (n : Int)) ≤ x ∧ x ≤ 0 := by
  unfold patternAxis at hx
  split at hx
  · have hb := hotAxis_bounds hWidth hx
    omega
  · have hb := coldAxis_bounds hWidth hx
    omega

/-- Any menu of length `< L` missing a mask `b : BitVec d` leaves an explicit
    integer point in grid `G_b` uncovered (at fixed base `ρ0` and width `n ≥ L + 1`). -/
theorem missing_mask_uncovered {d n L : Nat} (hWidth : L + 1 ≤ n)
    (ρ0 : Val) (menu : List (Proposal d)) (b : BitVec d)
    (hFew : menu.length < L) (hMiss : ∀ p ∈ menu, proposalMask d ρ0 p ≠ b) :
    ∃ ρ : Val,
      (∀ i < d, ρ i ∈ patternAxis d n L b i) ∧
      (∀ x ≥ d, ρ x = ρ0 x) ∧
      ∀ p ∈ menu, ¬ p.refutes (n : Int) ρ := by
  -- For each proposal whose hot coordinates are all nonzero, pick a cold
  -- coordinate where its hinge row is nonzero.
  let pickCold (p : Proposal d) : Option Row :=
    ((List.ofFn (id : Fin d → Fin d)).find? fun i =>
      !b.getMsbD i.val && !decide (rowZeroOn d ρ0 (p.hinge i))).map fun i => p.hinge i
  let badRows : List Row := menu.filterMap pickCold
  have hBadLen : badRows.length < L :=
    Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) hFew
  have hBadNonzero : ∀ r ∈ badRows, ¬ rowZeroOn d ρ0 r := by
    intro r hr
    obtain ⟨p, _, hPick⟩ := List.mem_filterMap.mp hr
    dsimp only [pickCold] at hPick
    cases hF : (List.ofFn (id : Fin d → Fin d)).find? (fun i =>
        !b.getMsbD i.val && !decide (rowZeroOn d ρ0 (p.hinge i))) with
    | none => simp [hF] at hPick
    | some i =>
      rw [hF] at hPick
      cases hPick
      have hCond := List.find?_some hF
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hCond
      exact hCond.2
  obtain ⟨ρ, hGrid, hFixed, hNonzero⟩ :=
    avoid_nonzero_rows_full d L ρ0 (patternAxis d n L b)
      (fun i _ => patternAxis_nodup_len d n L b i) badRows hBadLen hBadNonzero
  refine ⟨ρ, hGrid, hFixed, ?_⟩
  intro p hp hRef
  have hn2 : (2 : Int) ≤ (n : Int) := by omega
  have hPosD : 0 < p.den := p.den_pos
  obtain ⟨hKlo, hKhi, hHinge⟩ := (p.refutes_iff hn2 ρ).mp hRef
  -- Either `p` fails on a hot coordinate where `p.hinge i` is identically zero,
  -- or `pickCold p` picked a cold coordinate where `p.hinge i` is nonzero at `ρ`.
  by_cases hHotZero : ∃ i : Fin d, b.getMsbD i.val = true ∧ rowZeroOn d ρ0 (p.hinge i)
  · obtain ⟨i, hbi, hZero⟩ := hHotZero
    have hEvalZero : (p.hinge i).eval ρ = 0 :=
      (row_zero_on_offsets_iff d ρ0 (p.hinge i)).mp hZero ρ hFixed
    have hAxis : ρ i.val ∈ hotAxis L := by
      have := hGrid i.val i.isLt
      simpa [patternAxis, hbi] using this
    have hLo := (hotAxis_bounds hWidth hAxis).1
    have hScaled : p.den * (2 - (n : Int)) ≤ p.den * ρ i.val :=
      Int.mul_le_mul_of_nonneg_left hLo (by omega)
    have hPosJ : 0 < p.key ρ + p.den * ρ i.val := by
      rw [Int.mul_sub] at hKlo hScaled
      omega
    have hEq := hHinge i
    rw [hEvalZero] at hEq
    omega
  · have hColdNonzero : ∃ i : Fin d, b.getMsbD i.val = false ∧ ¬ rowZeroOn d ρ0 (p.hinge i) := by
      apply Classical.byContradiction
      intro hNoCold
      apply hMiss p hp
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      let fi : Fin d := ⟨i, hi⟩
      cases hbi : b.getMsbD i
      · apply Bool.eq_false_iff.mpr
        intro hMask
        have hNZ := (proposalMask_bit ρ0 p fi).mp hMask
        exact hNoCold ⟨fi, hbi, hNZ⟩
      · apply (proposalMask_bit ρ0 p fi).mpr
        intro hZero
        exact hHotZero ⟨fi, hbi, hZero⟩
    have hFindSome : ∃ i : Fin d,
        (List.ofFn (id : Fin d → Fin d)).find? (fun j =>
          !b.getMsbD j.val && !decide (rowZeroOn d ρ0 (p.hinge j))) = some i := by
      cases hF : (List.ofFn (id : Fin d → Fin d)).find? (fun j =>
          !b.getMsbD j.val && !decide (rowZeroOn d ρ0 (p.hinge j))) with
      | none =>
        obtain ⟨i, hbi, hNZ⟩ := hColdNonzero
        have hMem : i ∈ List.ofFn (id : Fin d → Fin d) := List.mem_ofFn.mpr ⟨i, rfl⟩
        have hBad := List.find?_eq_none.mp hF i hMem
        simp [hbi, hNZ] at hBad
      | some i => exact ⟨i, rfl⟩
    obtain ⟨i, hFind⟩ := hFindSome
    have hCond := List.find?_some hFind
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hCond
    have hInBad : p.hinge i ∈ badRows :=
      List.mem_filterMap.mpr ⟨p, hp, by simp [pickCold, hFind]⟩
    have hEvalNZ : (p.hinge i).eval ρ ≠ 0 := hNonzero (p.hinge i) hInBad
    have hAxis : ρ i.val ∈ coldAxis n L := by
      have := hGrid i.val i.isLt
      simpa [patternAxis, hCond.1] using this
    have hHi := (coldAxis_bounds hWidth hAxis).2
    have hScaled : p.den * ρ i.val ≤ p.den * (-(n : Int) - 1) :=
      Int.mul_le_mul_of_nonneg_left hHi (by omega)
    have hNonpos : p.key ρ + p.den * ρ i.val ≤ 0 := by
      rw [Int.mul_sub, Int.mul_neg] at hScaled
      omega
    have hEq := hHinge i
    have hMaxZero : max 0 (p.key ρ + p.den * ρ i.val) = 0 := by omega
    rw [hMaxZero] at hEq
    exact hEvalNZ hEq

/-- General exponential lower bound for flat affine menus: for every dimension
    `d ≥ 1`, integer width `n ≥ 2^d + 1`, and fixed base valuation `ρ0` on
    non-offset observations `≥ d`, any flat menu covering all integer offset
    tuples in `[-2n, 0]^d` has at least `2^d` entries. -/
theorem lower_bound_menu {d n : Nat} (hWidth : 2 ^ d + 1 ≤ n) (ρ0 : Val)
    (menu : List (Proposal d))
    (hCover : ∀ ρ : Val, (∀ x ≥ d, ρ x = ρ0 x) →
      (∀ i < d, -(2 * (n : Int)) ≤ ρ i ∧ ρ i ≤ 0) →
      ∃ p ∈ menu, p.refutes (n : Int) ρ) :
    2 ^ d ≤ menu.length := by
  apply Classical.byContradiction
  intro hSmall
  have hLt : menu.length < 2 ^ d := Nat.lt_of_not_ge hSmall
  have hMissExists : ∃ b ∈ vectors d, b ∉ menu.map (proposalMask d ρ0) := by
    apply Classical.byContradiction
    intro hAll
    have hIncl : ∀ b ∈ vectors d, b ∈ menu.map (proposalMask d ρ0) := fun b hb =>
      Classical.byContradiction fun hNot => hAll ⟨b, hb, hNot⟩
    have hLe : (vectors d).length ≤ (menu.map (proposalMask d ρ0)).length :=
      nodup_size (vectors_nodup d) hIncl
    rw [vectors_length, List.length_map] at hLe
    omega
  obtain ⟨b, _, hbMiss⟩ := hMissExists
  obtain ⟨ρ, hGrid, hFixed, hFail⟩ :=
    missing_mask_uncovered hWidth ρ0 menu b hLt
      (fun p hp eq => hbMiss (List.mem_map.mpr ⟨p, hp, eq⟩))
  obtain ⟨p, hp, hRef⟩ := hCover ρ hFixed (fun i hi => patternAxis_in_domain hWidth b (hGrid i hi))
  exact hFail p hp hRef

/-! ### Explicit instantiations for dimensions 1, 2, and 3 -/

theorem lower_bound_d1 (ρ0 : Val) (menu : List (Proposal 1))
    (hCover : ∀ ρ : Val, (∀ x ≥ 1, ρ x = ρ0 x) →
      (∀ i < 1, -6 ≤ ρ i ∧ ρ i ≤ 0) → ∃ p ∈ menu, p.refutes 3 ρ) :
    2 ≤ menu.length :=
  lower_bound_menu (d := 1) (n := 3) (by decide) ρ0 menu (by simpa using hCover)

theorem lower_bound_d2 (ρ0 : Val) (menu : List (Proposal 2))
    (hCover : ∀ ρ : Val, (∀ x ≥ 2, ρ x = ρ0 x) →
      (∀ i < 2, -10 ≤ ρ i ∧ ρ i ≤ 0) → ∃ p ∈ menu, p.refutes 5 ρ) :
    4 ≤ menu.length :=
  lower_bound_menu (d := 2) (n := 5) (by decide) ρ0 menu (by simpa using hCover)

theorem lower_bound_d3 (ρ0 : Val) (menu : List (Proposal 3))
    (hCover : ∀ ρ : Val, (∀ x ≥ 3, ρ x = ρ0 x) →
      (∀ i < 3, -18 ≤ ρ i ∧ ρ i ≤ 0) → ∃ p ∈ menu, p.refutes 9 ρ) :
    8 ≤ menu.length :=
  lower_bound_menu (d := 3) (n := 9) (by decide) ρ0 menu (by simpa using hCover)

/-! ### Matching `2^d` flat-menu upper bound and `1`-entry shared graph of maxima -/

def maskProposal (d : Nat) (N : Int) (b : BitVec d) : Proposal d where
  den := 1
  den_pos := by omega
  key _ := N
  hinge i := if b.getMsbD i.val then ⟨N, [(i.val, 1)]⟩ else ⟨0, []⟩

def upperMenu (d : Nat) (N : Int) : List (Proposal d) :=
  (vectors d).map (maskProposal d N)

theorem upperMenu_length (d : Nat) (N : Int) : (upperMenu d N).length = 2 ^ d := by
  simp [upperMenu, vectors_length]

/-- The `2^d` flat affine menu covers every observation `(N/q, s_i/q)` with
    common denominator `q > 0`, `n = N/q ≥ 2`, and `s_i ∈ [-2n, 0]`. -/
theorem upper_bound_menu (d : Nat) {q N : Int} (hq : 0 < q) (hN : 2 * q ≤ N) (s : Val) :
    ∃ p ∈ upperMenu d N,
      AdmitsCleared d q N q p.den s (p.key s) (fun i => (p.hinge i).eval s) ∧
      ¬ PostCleared d q N q q p.den (p.key s) (fun i => (p.hinge i).eval s) := by
  let b : BitVec d := bits d fun i => decide (0 ≤ N + s i)
  refine ⟨maskProposal d N b, List.mem_map.mpr ⟨b, Lattice.covered b, rfl⟩, ?_⟩
  rw [refutes_iff d hq (maskProposal d N b).den_pos hN]
  refine ⟨by simp [maskProposal]; omega, by simp [maskProposal], ?_⟩
  intro i
  simp only [maskProposal, b, read_bits i.isLt]
  by_cases h : 0 ≤ N + s i.val
  · simp only [h, decide_true, ↓reduceIte, Row.eval, Row.dot]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Row.eval, Row.dot]
    omega

/-- In contrast to a flat affine menu, a single tuple expression with `d`
    `max` nodes (`1 + d` coordinates, linear size) covers every rational
    observation `(N/q, s_i/q)` at once. -/
def sharedGraphHinge (d : Nat) (N : Int) (s : Val) (i : Fin d) : Int :=
  max 0 (N + s i.val)

theorem shared_graph_covers (d : Nat) {q N : Int} (hq : 0 < q) (hN : 2 * q ≤ N) (s : Val) :
    AdmitsCleared d q N q 1 s N (sharedGraphHinge d N s) ∧
    ¬ PostCleared d q N q q 1 N (sharedGraphHinge d N s) := by
  rw [refutes_iff d hq (by omega) hN]
  refine ⟨by omega, by omega, ?_⟩
  intro i
  simp [sharedGraphHinge]

/-! ### Concrete controls -/

/-- Fractional single-proposal control at `d = 1, n = 3`:
    `k = 5/2`, `j = 5(s + 4)/8` (cleared with `D = 8`, `K = 20`, `J = 5s + 20`)
    refutes both `s = -4` (`C(0)`) and `s = 0` (`H(0)`), showing one point per
    pattern does not suffice, yet fails at `s = -5` (`C(1)`). -/
def fractionalProposal : Proposal 1 where
  den := 8
  den_pos := by omega
  key _ := 20
  hinge _ := ⟨20, [(0, 5)]⟩

theorem fractional_control :
    fractionalProposal.refutes 3 (fun _ => -4) ∧
    fractionalProposal.refutes 3 (fun _ => 0) ∧
    ¬ fractionalProposal.refutes 3 (fun _ => -5) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fractionalProposal.refutes_iff (by omega)]
    refine ⟨by decide, by decide, fun i => ?_⟩
    rcases i with ⟨v, hv⟩
    have : v = 0 := by omega
    subst this
    simp [fractionalProposal, Row.eval, Row.dot]
    omega
  · rw [fractionalProposal.refutes_iff (by omega)]
    refine ⟨by decide, by decide, fun i => ?_⟩
    rcases i with ⟨v, hv⟩
    have : v = 0 := by omega
    subst this
    simp [fractionalProposal, Row.eval, Row.dot]
    omega
  · rw [fractionalProposal.refutes_iff (by omega)]
    rintro ⟨_, _, hJ⟩
    have h0 := hJ ⟨0, by decide⟩
    simp [fractionalProposal, Row.eval, Row.dot] at h0
    omega

/-- Concrete deleted-mask and duplicate-mask controls at `d = 2, n = 5`:
    removing mask `(true, false)` from `upperMenu 2 5`, or replacing it with
    a duplicate of `(false, false)` (restoring length 4), leaves the integer
    grid point `(s_0 = 0, s_1 = -6)` uncovered. -/
def missingMask2 : BitVec 2 := bits 2 fun i => i == 0

def witnessPoint2 : Val := fun i => if i = 0 then 0 else if i = 1 then -6 else 0

theorem maskProposal_fails_witness2 {b : BitVec 2} (hne : b ≠ missingMask2) :
    ¬ (maskProposal 2 5 b).refutes 5 witnessPoint2 := by
  rw [(maskProposal 2 5 b).refutes_iff (by omega)]
  rintro ⟨_, _, hJ⟩
  apply hne
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have h0 := hJ ⟨0, by decide⟩
  have h1 := hJ ⟨1, by decide⟩
  simp only [maskProposal, witnessPoint2, Row.eval] at h0 h1
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · cases hb0 : b.getMsbD 0
    · simp [hb0, Row.dot] at h0
      omega
    · simp [hb0, missingMask2, read_bits]
  · cases hb1 : b.getMsbD 1
    · simp [hb1, missingMask2, read_bits]
    · simp [hb1, Row.dot, witnessPoint2] at h1
      omega

theorem deleted_mask_uncovered :
    let deleted := ((vectors 2).filter (· != missingMask2)).map (maskProposal 2 5)
    deleted.length = 3 ∧ ∀ p ∈ deleted, ¬ p.refutes 5 witnessPoint2 := by
  refine ⟨by decide, ?_⟩
  intro p hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
  have hne : b ≠ missingMask2 := by
    have := (List.mem_filter.mp hb).2
    simpa using this
  exact maskProposal_fails_witness2 hne

theorem duplicate_mask_uncovered :
    let dup := maskProposal 2 5 0 ::
      ((vectors 2).filter (· != missingMask2)).map (maskProposal 2 5)
    dup.length = 4 ∧ ∀ p ∈ dup, ¬ p.refutes 5 witnessPoint2 := by
  refine ⟨by decide, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hTail
  · exact maskProposal_fails_witness2 (by decide)
  · exact deleted_mask_uncovered.2 p hTail

/-- Special row shapes: zero constant, nonzero constant, cancelling duplicate
    coefficients (summed by `Presburger.slope`), and a multi-offset row. -/
theorem special_rows_controls (ρ0 : Val) :
    rowZeroOn 2 ρ0 ⟨0, []⟩ ∧
    ¬ rowZeroOn 2 ρ0 ⟨7, []⟩ ∧
    rowZeroOn 2 ρ0 ⟨0, [(0, 1), (0, -1)]⟩ ∧
    ¬ rowZeroOn 2 ρ0 ⟨0, [(0, 2), (1, -3)]⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [Row.eval, Row.dot], fun i _ => by simp [slope, coefficient]⟩
  · intro ⟨hBase, _⟩
    simp [Row.eval, Row.dot] at hBase
  · refine ⟨by simp [Row.eval, Row.dot, baseVal], fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [slope, coefficient]
  · intro ⟨_, hSlopes⟩
    have h0 := hSlopes 0 (by decide)
    simp [slope, coefficient] at h0

end InvarGenT.Runtime.Shared.AffineMenu
