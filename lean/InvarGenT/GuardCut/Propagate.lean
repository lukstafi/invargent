import InvarGenT.GuardCut.Cut
import InvarGenT.Rational.Atoms

namespace InvarGenT.GuardCut
open InvarGenT.Rational

section AxisHelpers
variable (A : Axis)

private theorem axis_div_le_zero {n d : Int} (pos : 0 < d) :
    A.le (A.divide d (A.cast n)) (A.cast 0) ↔ n ≤ 0 := by
  rw [← A.scale pos, A.divisible pos, A.mul_cast, Int.mul_zero, A.cast_le]

private theorem axis_div_eq_zero {n d : Int} (pos : 0 < d) :
    A.divide d (A.cast n) = A.cast 0 ↔ n = 0 := by
  constructor
  · intro h
    have h1 := congrArg (A.mul d) h
    rw [A.divisible pos, A.mul_cast, Int.mul_zero] at h1
    have le1 : n ≤ 0 := (A.cast_le n 0).mp (h1 ▸ A.refl _)
    have le2 : 0 ≤ n := (A.cast_le 0 n).mp (h1.symm ▸ A.refl _)
    omega
  · intro h
    subst h
    have h1 : A.mul d (A.divide d (A.cast 0)) = A.mul d (A.cast 0) := by
      rw [A.divisible pos, A.mul_cast, Int.mul_zero]
    exact A.antisymm
      ((A.scale pos _ _).mp (h1 ▸ A.refl _))
      ((A.scale pos _ _).mp (h1.symm ▸ A.refl _))

private theorem axis_le_of_diff_nonneg {x y d : A.V}
    (diff : A.add x (A.neg y) = d) (nonneg : A.le (A.cast 0) d) :
    A.le y x := by
  have h : A.le (A.cast 0) (A.add x (A.neg y)) := diff ▸ nonneg
  rw [A.shift_right, A.zero_left, A.neg_neg] at h
  exact h

private theorem axis_le_of_diff_nonpos {x y d : A.V}
    (diff : A.add x (A.neg y) = d) (nonpos : A.le d (A.cast 0)) :
    A.le x y := by
  have h : A.le (A.add x (A.neg y)) (A.cast 0) := diff ▸ nonpos
  rw [A.shift, A.zero_left, A.neg_neg] at h
  exact h

private theorem axis_ne_zero_of_diff_neg {x y d : A.V}
    (diff : A.add x (A.neg y) = d) (neg : ¬ A.le (A.cast 0) d)
    (yle : A.le y (A.cast 0)) :
    x ≠ A.cast 0 := by
  intro hx
  apply neg
  rw [← diff, hx, A.zero_left]
  have h := (A.reverse (A.cast 0) y).mpr yle
  simpa [A.neg_cast] using h

end AxisHelpers

section PropagateRules
variable (A : Numbers) (ρ : Nat → A.V) (ι : Integers)

/-- Antisymmetry implicit equality (`NumLogic.ml:1687-1689, 1775-1781`). -/
theorem antisymm_implicit_eq {s t : Term}
    (h₁ : Atom.holds A ρ ι (.le s t)) (h₂ : Atom.holds A ρ ι (.le t s)) :
    Atom.holds A ρ ι (.eq s t) :=
  A.antisymm h₁ h₂

/-- Fourier–Motzkin transitivity (`NumLogic.ml:1782`). -/
theorem fm_trans {r s t : Term}
    (h₁ : Atom.holds A ρ ι (.le r s)) (h₂ : Atom.holds A ρ ι (.le s t)) :
    Atom.holds A ρ ι (.le r t) :=
  A.trans h₁ h₂

/-- `Opti (s, t)` supplies both weak inequalities (`NumLogic.ml:1724-1725`). -/
theorem opti_bounds {s t : Term} (h : Atom.holds A ρ ι (.opti s t)) :
    Atom.holds A ρ ι (.le s (.whole 0)) ∧ Atom.holds A ρ ι (.le t (.whole 0)) := by
  rw [Atom.holds, A.max_iff] at h
  simpa only [Atom.holds, Term.whole_eval] using And.intro h.1 h.2.1

/-- `propagate` on `Opti`: a nonzero constant left arm forces the right arm to zero
    (`NumLogic.ml:1858-1870`). -/
theorem propagate_opti_const_left {n d : Int} (pos : 0 < d) {t : Term}
    (h : Atom.holds A ρ ι (.opti (.rat n d pos) t)) (nz : n ≠ 0) :
    Atom.holds A ρ ι (.eq t (.whole 0)) := by
  rw [Atom.holds, A.max_iff] at h
  rcases h.2.2 with hl | hr
  · exact False.elim (nz ((axis_div_eq_zero A.toAxis pos).mp hl))
  · simpa only [Atom.holds, Term.whole_eval] using hr

/-- `propagate` on `Opti`: a nonzero constant right arm forces the left arm to zero. -/
theorem propagate_opti_const_right {n d : Int} (pos : 0 < d) {s : Term}
    (h : Atom.holds A ρ ι (.opti s (.rat n d pos))) (nz : n ≠ 0) :
    Atom.holds A ρ ι (.eq s (.whole 0)) := by
  rw [Atom.holds, A.max_iff] at h
  rcases h.2.2 with hl | hr
  · simpa only [Atom.holds, Term.whole_eval] using hl
  · exact False.elim (nz ((axis_div_eq_zero A.toAxis pos).mp hr))

/-- `propagate` on `Opti`: when `s - t = n/d ≥ 0`, `s = 0` is forced
    (`NumLogic.ml:1864-1870`). -/
theorem propagate_opti_diff_nonneg {s t : Term} {n d : Int} (pos : 0 < d)
    (h : Atom.holds A ρ ι (.opti s t))
    (diff : A.add (s.eval A ρ ι) (A.neg (t.eval A ρ ι)) = A.divide d (A.cast n))
    (nonneg : 0 ≤ n) :
    Atom.holds A ρ ι (.eq s (.whole 0)) := by
  rw [Atom.holds, A.max_iff] at h
  have dnonneg : A.le (A.cast 0) (A.divide d (A.cast n)) := by
    rw [← A.scale pos, A.divisible pos, A.mul_cast, Int.mul_zero, A.cast_le]
    exact nonneg
  have hts : A.le (t.eval A ρ ι) (s.eval A ρ ι) :=
    axis_le_of_diff_nonneg A.toAxis diff dnonneg
  rw [Atom.holds, Term.whole_eval]
  rcases h.2.2 with hs | ht
  · exact hs
  · exact A.antisymm h.1 (ht ▸ hts)

/-- `propagate` on `Opti`: when `s - t = n/d < 0`, `t = 0` is forced. -/
theorem propagate_opti_diff_neg {s t : Term} {n d : Int} (pos : 0 < d)
    (h : Atom.holds A ρ ι (.opti s t))
    (diff : A.add (s.eval A ρ ι) (A.neg (t.eval A ρ ι)) = A.divide d (A.cast n))
    (neg : n < 0) :
    Atom.holds A ρ ι (.eq t (.whole 0)) := by
  rw [Atom.holds, A.max_iff] at h
  have dneg : ¬ A.le (A.cast 0) (A.divide d (A.cast n)) := by
    rw [← A.scale pos, A.divisible pos, A.mul_cast, Int.mul_zero, A.cast_le]
    omega
  rw [Atom.holds, Term.whole_eval]
  rcases h.2.2 with hs | ht
  · exact False.elim (axis_ne_zero_of_diff_neg A.toAxis diff dneg h.2.1 hs)
  · exact ht

/-- `propagate` on `Subopti`: a strictly positive constant left arm forces
    the right arm nonpositive (`NumLogic.ml:1858-1872`). -/
theorem propagate_subopti_const_left {n d : Int} (pos : 0 < d) {t : Term}
    (h : Atom.holds A ρ ι (.subopti (.rat n d pos) t)) (gt0 : 0 < n) :
    Atom.holds A ρ ι (.le t (.whole 0)) := by
  rw [Atom.holds, A.min_iff] at h
  rcases h with hl | hr
  · have hle : n ≤ 0 := (axis_div_le_zero A.toAxis pos).mp hl
    omega
  · simpa only [Atom.holds, Term.whole_eval] using hr

/-- `propagate` on `Subopti`: a strictly positive constant right arm forces
    the left arm nonpositive. -/
theorem propagate_subopti_const_right {n d : Int} (pos : 0 < d) {s : Term}
    (h : Atom.holds A ρ ι (.subopti s (.rat n d pos))) (gt0 : 0 < n) :
    Atom.holds A ρ ι (.le s (.whole 0)) := by
  rw [Atom.holds, A.min_iff] at h
  rcases h with hl | hr
  · simpa only [Atom.holds, Term.whole_eval] using hl
  · have hle : n ≤ 0 := (axis_div_le_zero A.toAxis pos).mp hr
    omega

/-- `propagate` on `Subopti`: when `s - t = n/d ≤ 0`, arm `t` implies arm `s`,
    so `s ≤ 0` is entailed (`NumLogic.ml:1864-1872`). -/
theorem propagate_subopti_diff_nonpos {s t : Term} {n d : Int} (pos : 0 < d)
    (h : Atom.holds A ρ ι (.subopti s t))
    (diff : A.add (s.eval A ρ ι) (A.neg (t.eval A ρ ι)) = A.divide d (A.cast n))
    (nonpos : n ≤ 0) :
    Atom.holds A ρ ι (.le s (.whole 0)) := by
  rw [Atom.holds, A.min_iff] at h
  have dnonpos : A.le (A.divide d (A.cast n)) (A.cast 0) :=
    (axis_div_le_zero A.toAxis pos).mpr nonpos
  have hst : A.le (s.eval A ρ ι) (t.eval A ρ ι) :=
    axis_le_of_diff_nonpos A.toAxis diff dnonpos
  rw [Atom.holds, Term.whole_eval]
  rcases h with hs | ht
  · exact hs
  · exact A.trans hst ht

/-- `propagate` on `Subopti`: when `s - t = n/d > 0`, arm `s` implies arm `t`,
    so `t ≤ 0` is entailed. -/
theorem propagate_subopti_diff_pos {s t : Term} {n d : Int} (pos : 0 < d)
    (h : Atom.holds A ρ ι (.subopti s t))
    (diff : A.add (s.eval A ρ ι) (A.neg (t.eval A ρ ι)) = A.divide d (A.cast n))
    (gt0 : 0 < n) :
    Atom.holds A ρ ι (.le t (.whole 0)) := by
  rw [Atom.holds, A.min_iff] at h
  have dnonneg : A.le (A.cast 0) (A.divide d (A.cast n)) := by
    rw [← A.scale pos, A.divisible pos, A.mul_cast, Int.mul_zero, A.cast_le]
    omega
  have hts : A.le (t.eval A ρ ι) (s.eval A ρ ι) :=
    axis_le_of_diff_nonneg A.toAxis diff dnonneg
  rw [Atom.holds, Term.whole_eval]
  rcases h with hs | ht
  · exact A.trans hts hs
  · exact ht

/-- Positive-combination tautology filter (`NumLogic.ml:1875-1878`): if a
    strictly positive integer combination of `s` and `t` is nonpositive,
    then `s ≤ 0 ∨ t ≤ 0` holds unconditionally and can be dropped. -/
theorem subopti_pos_comb_taut {s t : Term} {a b : Int} (ha : 0 < a) (hb : 0 < b)
    (comb : A.le (A.add (A.mul a (s.eval A ρ ι)) (A.mul b (t.eval A ρ ι))) (A.cast 0)) :
    Atom.holds A ρ ι (.subopti s t) := by
  rw [Atom.holds, A.min_iff]
  by_cases hs : A.le (s.eval A ρ ι) (A.cast 0)
  · exact Or.inl hs
  · refine Or.inr ?_
    have s_ge : A.le (A.cast 0) (s.eval A ρ ι) := A.strict_of_not hs
    have as_ge : A.le (A.cast 0) (A.mul a (s.eval A ρ ι)) := by
      have h := (A.scale ha (A.cast 0) (s.eval A ρ ι)).mpr s_ge
      simpa [A.mul_cast] using h
    have bt_le : A.le (A.mul b (t.eval A ρ ι)) (A.cast 0) := by
      have step : A.le (A.add (A.cast 0) (A.mul b (t.eval A ρ ι)))
          (A.add (A.mul a (s.eval A ρ ι)) (A.mul b (t.eval A ρ ι))) :=
        (A.translate _ _ _).mpr as_ge
      rw [A.zero_left] at step
      exact A.trans step comb
    have h := (A.scale hb (t.eval A ρ ι) (A.cast 0)).mp
      (by simpa [A.mul_cast] using bt_le)
    exact h

end PropagateRules

section TwoClientRational
variable (A : Numbers)

/-- Rational counterpart of `GroundedClients.flag_zero_key`: over any
    `Numbers` model (including rationals), `f = 0`, `0 ≤ k`, and
    `min(k, 1 - f) ≤ 0` force `k = 0`. -/
theorem flag_zero_key_rational {f k : A.V}
    (hf : f = A.cast 0) (hk : A.le (A.cast 0) k)
    (disj : A.minLE k (A.add (A.cast 1) (A.neg f)) (A.cast 0)) :
    k = A.cast 0 := by
  rw [A.min_iff] at disj
  rcases disj with hle | hbad
  · exact A.antisymm hle hk
  · rw [hf, A.neg_cast, A.cast_add, show (1 : Int) + -0 = 1 by decide] at hbad
    have : (1 : Int) ≤ 0 := (A.cast_le 1 0).mp hbad
    omega

/-- Two-client admission predicate at width `n`, flag `f`, key `k`. -/
def ClientAdm (f n k : A.V) : Prop :=
  A.le (A.cast 0) f ∧ A.le f (A.cast 1) ∧ A.le (A.cast 2) n ∧
  A.le (A.cast 0) k ∧ A.le k n ∧ A.minLE k (A.add (A.cast 1) (A.neg f)) (A.cast 0)

/-- Two-client package opening predicate at width `n`, flag `f`, key `k`, payload `r`. -/
def ClientOpen (f n k r : A.V) : Prop :=
  A.le (A.cast 0) r ∧ A.le r f ∧
  A.minLE (A.add (A.add k r) (A.neg n)) (A.add n (A.neg k)) (A.cast 0)

/-- Order `0, 1` (unconditional cut): only the first client's flag-0 admission
    is unconditional (`P`); the second client's flag-1 admission `A₂` is guarded
    by the first opening `O₁`. `P` forces `k₁ = 0` globally, licensing `k₁ = 0`
    in both `O₁ → A₂` and `O₁ ∧ O₂ → C₂`. -/
theorem two_client_order_01 {f₁ n₁ k₁ r₁ f₂ n₂ k₂ r₂ : A.V} {C₂ : Prop} :
    let P := f₁ = A.cast 0 ∧ n₁ = A.cast 4 ∧ ClientAdm A f₁ n₁ k₁
    let O₁ := ClientOpen A f₁ n₁ k₁ r₁
    let A₂ := f₂ = A.cast 1 ∧ n₂ = A.cast 4 ∧ ClientAdm A f₂ n₂ k₂
    let O₂ := ClientOpen A f₂ n₂ k₂ r₂
    (P ∧ (O₁ → A₂) ∧ (O₁ ∧ O₂ → C₂)) ↔
    (P ∧ (O₁ ∧ k₁ = A.cast 0 → A₂) ∧ ((O₁ ∧ O₂) ∧ k₁ = A.cast 0 → C₂)) := by
  intro P O₁ A₂ O₂
  have force : P → k₁ = A.cast 0 := fun ⟨hf, _, hadm⟩ =>
    flag_zero_key_rational A hf hadm.2.2.2.1 hadm.2.2.2.2.2
  have h := GroundedClients.guarded_cut (P := P) (H := k₁ = A.cast 0)
    (I := Bool)
    (D := fun b => if b then O₁ else O₁ ∧ O₂)
    (C := fun b => if b then A₂ else C₂) force
  simpa [Bool.forall_bool, and_comm, and_left_comm, and_assoc] using h

/-- At flag `1` and width `4`, the key `k = 1` is admitted, so flag `1`
    does not force `k = 0`. -/
theorem flag_one_admits_nonzero :
    ClientAdm A (A.cast 1) (A.cast 4) (A.cast 1) ∧ A.cast 1 ≠ A.cast 0 := by
  refine ⟨⟨(A.cast_le 0 1).mpr (by decide), (A.cast_le 1 1).mpr (by decide),
    (A.cast_le 2 4).mpr (by decide), (A.cast_le 0 1).mpr (by decide),
    (A.cast_le 1 4).mpr (by decide), ?_⟩, ?_⟩
  · rw [A.min_iff]
    refine Or.inr ?_
    rw [A.neg_cast, A.cast_add, show (1 : Int) + -1 = 0 by decide]
    exact A.refl _
  · intro h
    have : (1 : Int) ≤ 0 := (A.cast_le 1 0).mp (h ▸ A.refl _)
    omega

/-- Order `1, 0` (ranked conditional cut via `ranked_cut_supplied`):
    row `0` (`rank = 1`, `O₁ → A₂`) supplies `k₂ = 0` under `O₁` to row `1`
    (`rank = 2`, `O₁ ∧ O₂ → C₂`), because `O₁ ∧ O₂ → O₁`. -/
theorem two_client_order_10 {f₁ n₁ k₁ r₁ f₂ n₂ k₂ r₂ : A.V} {C₂ : Prop} :
    let P := f₁ = A.cast 1 ∧ n₁ = A.cast 4 ∧ ClientAdm A f₁ n₁ k₁
    let O₁ := ClientOpen A f₁ n₁ k₁ r₁
    let A₂ := f₂ = A.cast 0 ∧ n₂ = A.cast 4 ∧ ClientAdm A f₂ n₂ k₂
    let O₂ := ClientOpen A f₂ n₂ k₂ r₂
    (P ∧ (O₁ → A₂) ∧ (O₁ ∧ O₂ → C₂)) ↔
    (P ∧ (O₁ → A₂) ∧ ((O₁ ∧ O₂) ∧ k₂ = A.cast 0 → C₂)) := by
  intro P O₁ A₂ O₂
  let D : Bool → Prop := fun b => if b then O₁ ∧ O₂ else O₁
  let C : Bool → Prop := fun b => if b then C₂ else A₂
  let H : Bool → Prop := fun b => if b then k₂ = A.cast 0 else True
  let rank : Bool → Nat := fun b => if b then 2 else 1
  have h := ranked_cut_supplied (P := P) (D := D) (C := C) (H := H) rank (by
    intro i _ _ prev
    cases i
    · trivial
    · have a2 : A₂ := prev false (by decide) (fun h => h.1)
      exact flag_zero_key_rational A a2.1 a2.2.2.2.2.2.1 a2.2.2.2.2.2.2.2)
  simpa [D, C, H, Bool.forall_bool, and_comm, and_left_comm, and_assoc] using h

/-- Outside `O₁`, the guarded provider `O₁ → A₂` holds vacuously while `k₂ ≠ 0`,
    so `O₁ → A₂` does not justify importing `k₂ = 0` unconditionally. -/
theorem two_client_order_10_outside_O1 :
    let f₁ := A.cast 1
    let n₁ := A.cast 4
    let k₁ := A.cast 2
    let r₁ := A.cast 3
    let f₂ := A.cast 0
    let n₂ := A.cast 4
    let k₂ := A.cast 1
    ClientAdm A f₁ n₁ k₁ ∧
    ¬ ClientOpen A f₁ n₁ k₁ r₁ ∧
    (ClientOpen A f₁ n₁ k₁ r₁ → ClientAdm A f₂ n₂ k₂) ∧
    k₂ ≠ A.cast 0 := by
  intro f₁ n₁ k₁ r₁ f₂ n₂ k₂
  have notO₁ : ¬ ClientOpen A f₁ n₁ k₁ r₁ := by
    intro h
    have bad : (3 : Int) ≤ 1 := (A.cast_le 3 1).mp h.2.1
    omega
  refine ⟨?_, notO₁, fun h => False.elim (notO₁ h), ?_⟩
  · refine ⟨(A.cast_le 0 1).mpr (by decide), (A.cast_le 1 1).mpr (by decide),
      (A.cast_le 2 4).mpr (by decide), (A.cast_le 0 2).mpr (by decide),
      (A.cast_le 2 4).mpr (by decide), ?_⟩
    rw [A.min_iff]
    refine Or.inr ?_
    rw [A.neg_cast, A.cast_add, show (1 : Int) + -1 = 0 by decide]
    exact A.refl _
  · intro h
    have : (1 : Int) ≤ 0 := (A.cast_le 1 0).mp (h ▸ A.refl _)
    omega

end TwoClientRational
end InvarGenT.GuardCut
