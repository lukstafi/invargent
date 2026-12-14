import InvarGenT.Uniform.Select
import InvarGenT.Rational.Transfer
import InvarGenT.Rational.Free
import InvarGenT.Rational.Sharp

namespace InvarGenT.Uniform
open InvarGenT.Rational

/-! ### Compiling mixed atoms and cells to `InvarGenT.Rational.Formula Unit` -/

def Atom.toFormula (a : Atom) : Rational.Formula Unit :=
  if a.strict then .neg (.cmp (.scale (-1) a.lin) (fun _ => -a.const))
  else .cmp a.lin (fun _ => a.const)

theorem Atom.toFormula_holds (A : Axis) (ρ : Nat → A.V) (a : Atom) :
    a.toFormula.holds A ρ () ↔ a.holds A ρ := by
  unfold Atom.toFormula Atom.holds
  cases a.strict
  · rfl
  · simp only [↓reduceIte, Rational.Formula.holds, Linear.eval]
    apply not_congr
    rw [← Axis.neg, ← A.neg_cast, A.reverse]

def Cell.toFormula : Cell → Rational.Formula Unit
  | [] => .test (fun _ => True)
  | a :: rest => .both a.toFormula (Cell.toFormula rest)

theorem Cell.toFormula_holds (A : Axis) (ρ : Nat → A.V) (c : Cell) :
    c.toFormula.holds A ρ () ↔ Cell.holds A ρ c := by
  induction c with
  | nil =>
      constructor
      · intro _; exact Cell.holds_nil A ρ
      · intro _; trivial
  | cons a rest ih =>
      simp only [Cell.toFormula, Rational.Formula.holds, Atom.toFormula_holds, ih]
      constructor
      · rintro ⟨ha, hr⟩ b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ha
        · exact hr b hb'
      · intro h
        exact ⟨h a List.mem_cons_self, fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

def DNF.toFormula : DNF → Rational.Formula Unit
  | [] => .test (fun _ => False)
  | c :: rest => Rational.Formula.either c.toFormula (DNF.toFormula rest)

theorem DNF.toFormula_holds (A : Axis) (ρ : Nat → A.V) (d : DNF) :
    d.toFormula.holds A ρ () ↔ DNF.holds A ρ d := by
  induction d with
  | nil =>
      constructor
      · intro h; cases h
      · rintro ⟨_, hc, _⟩; cases hc
  | cons c rest ih =>
      simp only [DNF.toFormula, Rational.Formula.holds_either, Cell.toFormula_holds, ih]
      constructor
      · rintro (hc | ⟨c', hc', h'⟩)
        · exact ⟨c, List.mem_cons_self, hc⟩
        · exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
      · rintro ⟨c', hc', h'⟩
        rcases List.mem_cons.mp hc' with rfl | hc''
        · exact Or.inl h'
        · exact Or.inr ⟨c', hc'', h'⟩

/-- Existential quantification over `d` coordinates occupying slots `0 .. d - 1`
    in the inner formula (matching `pushMany`). -/
def someNums : Nat → Rational.Formula Unit → Rational.Formula Unit
  | 0, p => p
  | d + 1, p => someNums d (.someNum p)

theorem holds_someNums (A : Axis) (ρ : Nat → A.V) :
    ∀ (d : Nat) (p : Rational.Formula Unit),
      (someNums d p).holds A ρ () ↔ ∃ ks : Fin d → A.V, p.holds A (pushMany ks ρ) ()
  | 0, p => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | d + 1, p => by
      simp only [someNums]
      rw [holds_someNums A ρ d (.someNum p)]
      constructor
      · rintro ⟨ks, k0, h⟩
        exact ⟨finCons k0 ks, h⟩
      · rintro ⟨ks, h⟩
        exact ⟨fun i => ks i.succ, ks 0, h⟩

/-! ### Rational-to-real transfer corollaries of `Formula.rational_iff` and `Formula.valid_iff` -/

/-- Per-input transfer at rational parameters `ρ`: direct corollary of `Formula.rational_iff`
    (`Rational/Transfer.lean`), covering fixed-input pointwise exclusion `Ψ(x)` and `Bad_t(x)`. -/
theorem fixedInput_transfer (A : Axis) (p : Rational.Formula Unit) (ρ : Nat → A.Q.V) :
    p.holds A.Q ρ () ↔ p.holds A (A.embed ∘ ρ) () :=
  Rational.Formula.rational_iff A p () ρ

/-- Closed-sentence transfer: direct corollary of `Formula.valid_iff` / `Formula.sat_iff`
    (`Rational/Free.lean`), covering global `∀ x. Ψ(x)` and the direct arithmetic criterion `Φ_t`. -/
theorem closed_valid_transfer (A : Axis) (p : Rational.Formula Unit) :
    p.Valid A.Q ↔ p.Valid A :=
  Rational.Formula.valid_iff A.Q A p

theorem closed_sat_transfer (A : Axis) (p : Rational.Formula Unit) :
    p.Sat A.Q ↔ p.Sat A :=
  Rational.Formula.sat_iff A.Q A p

/-- Rational key existence in `A_x ∩ W` at a fixed rational input `ρ`,
    obtained directly from `Formula.rational_iff` without baking `ρ` into integer constants. -/
theorem openBox_rational_key (A : Axis) (ρ : Nat → A.Q.V) (d : Nat) (adm : DNF)
    (W : RationalBox d) :
    (∃ ks : Fin d → A.Q.V, DNF.holds A.Q (pushMany ks ρ) adm ∧ W.mem A.Q ks) ↔
    (∃ ks : Fin d → A.V, DNF.holds A (pushMany ks (A.embed ∘ ρ)) adm ∧ W.mem A ks) := by
  have htr := Rational.Formula.rational_iff A (someNums d (intersectBox adm W).toFormula) () ρ
  rw [holds_someNums, holds_someNums] at htr
  simpa only [DNF.toFormula_holds, intersectBox_holds] using htr

/-! ### Direct uniform-bound criterion `Bad` / `UniformBound`, padding, and finite box covers -/

/-- Failure predicate `Bad_t(x)`: input `x` has a live guard `G x r` yet no `t` admitted keys
    refute every guarded observation at `x`. -/
def Bad {A : Axis} {d s : Nat}
    (G : (Nat → A.V) → (Fin s → A.V) → Prop)
    (Adm : (Nat → A.V) → (Fin d → A.V) → Prop)
    (B : (Nat → A.V) → (Fin d → A.V) → (Fin s → A.V) → Prop)
    (t : Nat) (x : Nat → A.V) : Prop :=
  (∃ r, G x r) ∧
    ¬ ∃ ks : Fin t → Fin d → A.V,
      (∀ j, Adm x (ks j)) ∧ ∀ r, G x r → ∃ j, ¬ B x (ks j) r

/-- Direct uniform-bound criterion `Φ_t`: `Bad_t(x)` is empty on the legal input domain `X`. -/
def UniformBound {A : Axis} {d s : Nat}
    (X : (Nat → A.V) → Prop)
    (G : (Nat → A.V) → (Fin s → A.V) → Prop)
    (Adm : (Nat → A.V) → (Fin d → A.V) → Prop)
    (B : (Nat → A.V) → (Fin d → A.V) → (Fin s → A.V) → Prop)
    (t : Nat) : Prop :=
  ∀ x, X x → ¬ Bad G Adm B t x

/-- Padding monotonicity: any nonempty `t₁`-key certificate pads by repetition to `t₂ ≥ t₁`. -/
theorem uniformBound_mono {A : Axis} {d s : Nat}
    {X : (Nat → A.V) → Prop}
    {G : (Nat → A.V) → (Fin s → A.V) → Prop}
    {Adm : (Nat → A.V) → (Fin d → A.V) → Prop}
    {B : (Nat → A.V) → (Fin d → A.V) → (Fin s → A.V) → Prop}
    {t₁ t₂ : Nat} (hpos : 0 < t₁) (hle : t₁ ≤ t₂)
    (h : UniformBound X G Adm B t₁) :
    UniformBound X G Adm B t₂ := by
  intro x hx ⟨hlive, hno⟩
  apply h x hx
  refine ⟨hlive, ?_⟩
  rintro ⟨ks, hadm, hcov⟩
  apply hno
  let pad : Fin t₂ → Fin d → A.V := fun j =>
    if hj : j.val < t₁ then ks ⟨j.val, hj⟩ else ks ⟨0, hpos⟩
  refine ⟨pad, ?_, ?_⟩
  · intro j
    unfold pad
    split
    · exact hadm _
    · exact hadm _
  · intro r hr
    obtain ⟨j, hj⟩ := hcov r hr
    refine ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩, ?_⟩
    unfold pad
    simp only [j.isLt, ↓reduceDIte]
    exact hj

/-- From a finite rational open-box cover of the joint guard (as produced by applying
    `CompactGuards.finite_fixed` to rational box pairs `(U, W)` over `ℝ`), `selectOpenBox`
    constructs `N` explicit piecewise rational-affine partial choices covering the guard,
    preserving rationality at rational inputs, and discharging `UniformBound` at `t = N`. -/
theorem finite_box_cover_to_uniform (A : Axis) {d s : Nat}
    (adm : DNF)
    (X : (Nat → A.V) → Prop)
    (G : (Nat → A.V) → (Fin s → A.V) → Prop)
    (B : (Nat → A.V) → (Fin d → A.V) → (Fin s → A.V) → Prop)
    (boxes : List (RationalBox d))
    (U : Fin boxes.length → (Nat → A.V) → (Fin s → A.V) → Prop)
    (refutes : ∀ j x r k, U j x r → (boxes[j]).mem A k → ¬ B x k r)
    (hits : ∀ j x r, U j x r → ∃ k, DNF.holds A (pushMany k x) adm ∧ (boxes[j]).mem A k)
    (covers : ∀ x r, X x → G x r → ∃ j, U j x r) :
    let policies : Fin boxes.length → List (Piece d) := fun j => selectOpenBox d adm boxes[j]
    (∀ j x k, evalPieces A (policies j) x = some k → DNF.holds A (pushMany k x) adm) ∧
    (∀ x r, X x → G x r → ∃ j k, evalPieces A (policies j) x = some k ∧ ¬ B x k r) ∧
    (∀ j (x : Nat → A.Q.V), evalPieces A (policies j) (A.embed ∘ x) =
      (evalPieces A.Q (policies j) x).map (fun ks i => A.embed (ks i))) ∧
    UniformBound X G (fun x k => DNF.holds A (pushMany k x) adm) B boxes.length := by
  intro policies
  have hlegal : ∀ j x k, evalPieces A (policies j) x = some k → DNF.holds A (pushMany k x) adm :=
    fun j x k h => (selectOpenBox_sound A x d adm boxes[j] h).1
  have hcov : ∀ x r, X x → G x r → ∃ j k, evalPieces A (policies j) x = some k ∧ ¬ B x k r := by
    intro x r hx hr
    obtain ⟨j, hj⟩ := covers x r hx hr
    obtain ⟨k, hk⟩ := (selectOpenBox_some_iff A x d adm boxes[j]).mpr (hits j x r hj)
    exact ⟨j, k, hk, refutes j x r k hj (selectOpenBox_sound A x d adm boxes[j] hk).2⟩
  have hrat : ∀ j (x : Nat → A.Q.V), evalPieces A (policies j) (A.embed ∘ x) =
      (evalPieces A.Q (policies j) x).map (fun ks i => A.embed (ks i)) :=
    fun j x => selectOpenBox_rational A x d adm boxes[j]
  refine ⟨hlegal, hcov, hrat, ?_⟩
  intro x hx ⟨⟨r0, hr0⟩, hno⟩
  obtain ⟨j0, k0, hk0, _⟩ := hcov x r0 hx hr0
  let tuple : Fin boxes.length → Fin d → A.V := fun j =>
    match evalPieces A (policies j) x with
    | some k => k
    | none => k0
  apply hno
  refine ⟨tuple, ?_, ?_⟩
  · intro j
    unfold tuple
    cases h : evalPieces A (policies j) x with
    | some k => exact hlegal j x k h
    | none => exact hlegal j0 x k0 hk0
  · intro r hr
    obtain ⟨j, k, hk, href⟩ := hcov x r hx hr
    refine ⟨j, ?_⟩
    unfold tuple
    rw [hk]
    exact href

/-- Policy extraction from a supplied rational-linear DNF `certDNF` representing the
    `t`-key certificate relation `C_t(k_1, ..., k_t, x)`: whenever `C_t` is satisfiable
    at every live input, `selectDNF` produces a single-valued piecewise rational-affine
    `t`-key tuple selector preserving rationality. -/
theorem select_from_certificate_dnf (A : Axis) {td : Nat}
    (certDNF : DNF) (live : (Nat → A.V) → Prop)
    (hcover : ∀ x, live x → ∃ ks : Fin td → A.V, DNF.holds A (pushMany ks x) certDNF) :
    (∀ x, live x → ∃ ks, evalPieces A (selectDNF td certDNF) x = some ks ∧
      DNF.holds A (pushMany ks x) certDNF) ∧
    (∀ (x : Nat → A.Q.V), evalPieces A (selectDNF td certDNF) (A.embed ∘ x) =
      (evalPieces A.Q (selectDNF td certDNF) x).map (fun ks i => A.embed (ks i))) := by
  refine ⟨?_, fun x => evalPieces_embed A (selectDNF td certDNF) x⟩
  intro x hx
  obtain ⟨ks, hks⟩ := (selectDNF_eval_some_iff A x td certDNF).mpr (hcover x hx)
  exact ⟨ks, hks, selectDNF_eval_sound A x td certDNF hks⟩

/-! ### General restriction controls -/

/-- Strict-face necessity: over any Archimedean `Axis` (including `A.Q` via `Axis.arch_subsort`),
    no weak-only (closed) cell can describe the strict half-open projection `(0, 1]` of the
    1D shrinking triangle `0 ≤ k ≤ x ≤ 1` intersected with the open box `(0, 1)`. -/
theorem strict_face_necessary (A : Axis) (arch : A.Archimedean) (ρ : Nat → A.V)
    (c : Cell) (hweak : ∀ a ∈ c, a.strict = false) :
    ¬ (∀ x : A.V, Cell.holds A (push x ρ) c ↔ (¬ A.le x (A.cast 0) ∧ A.le x (A.cast 1))) := by
  intro heq
  have hnot0 : ¬ Cell.holds A (push (A.cast 0) ρ) c := by
    intro h0
    exact ((heq (A.cast 0)).mp h0).1 (A.refl _)
  have hex : ∃ a ∈ c, ¬ a.holds A (push (A.cast 0) ρ) := by
    apply Classical.byContradiction
    intro hall
    apply hnot0
    intro a ha
    exact Classical.byContradiction fun bad => hall ⟨a, ha, bad⟩
  obtain ⟨a, ha, hbad⟩ := hex
  have hstr := hweak a ha
  unfold Atom.holds at hbad
  rw [hstr] at hbad
  simp only [Bool.false_eq_true, ↓reduceIte] at hbad
  -- At x = 0, `a.lin.eval A (push 0 ρ) = a.lin.tail.eval A ρ > a.const`.
  have h0eval : a.lin.eval A (push (A.cast 0) ρ) = a.lin.tail.eval A ρ := by
    rw [a.lin.separate, A.mul_cast, Int.mul_zero, A.zero_left]
  rw [h0eval] at hbad
  let ε := A.add (a.lin.tail.eval A ρ) (A.neg (A.cast a.const))
  have hεpos : ¬ A.le ε (A.cast 0) := by
    intro hle
    apply hbad
    have h := (A.shift (a.lin.tail.eval A ρ) (A.neg (A.cast a.const)) (A.cast 0)).mp hle
    rwa [A.zero_left, A.neg_neg] at h
  obtain ⟨d, hd, h1le⟩ := arch ε hεpos
  let M : Int := (a.lin.coeff.natAbs : Int) + 1
  have hMpos : 0 < M := by unfold M; omega
  let N : Int := M * d
  have hNpos : 0 < N := Int.mul_pos hMpos hd
  have hNge1 : 1 ≤ N := by omega
  let x := A.divide N (A.cast 1)
  have hxpos : ¬ A.le x (A.cast 0) := by
    intro hle
    have hs := (A.scale hNpos _ _).mpr hle
    rw [A.divisible hNpos, A.mul_cast, Int.mul_zero, A.cast_le] at hs
    omega
  have hxle1 : A.le x (A.cast 1) := by
    rw [← A.scale hNpos, A.divisible hNpos, A.mul_cast, Int.mul_one, A.cast_le]
    exact hNge1
  have hcx : Cell.holds A (push x ρ) c := (heq x).mpr ⟨hxpos, hxle1⟩
  have hax := hcx a ha
  unfold Atom.holds at hax
  rw [hstr] at hax
  simp only [Bool.false_eq_true, ↓reduceIte] at hax
  rw [a.lin.separate] at hax
  have hshift : A.le (A.add (A.mul a.lin.coeff x) ε) (A.cast 0) := by
    have h1 := (A.translate _ _ (A.neg (A.cast a.const))).mpr hax
    rwa [A.add_neg, A.assoc] at h1
  have hscaled := (A.scale hNpos _ _).mpr hshift
  rw [A.mul_add, A.mul_swap N a.lin.coeff x, A.divisible hNpos, A.mul_cast, Int.mul_one,
    A.mul_cast, Int.mul_zero] at hscaled
  have hMle : A.le (A.cast M) (A.mul N ε) := by
    have h := (A.scale hMpos _ _).mpr h1le
    rw [A.mul_cast, Int.mul_one, A.mul_mul] at h
    exact h
  have hsum : A.le (A.cast (a.lin.coeff + M)) (A.add (A.cast a.lin.coeff) (A.mul N ε)) := by
    rw [← A.cast_add, A.comm (A.cast a.lin.coeff), A.comm (A.cast a.lin.coeff)]
    exact (A.translate _ _ (A.cast a.lin.coeff)).mpr hMle
  have hcontra := (A.cast_le _ _).mp (A.trans hsum hscaled)
  unfold M at hcontra
  omega

/-- Integer-sort obstruction: on the odd-width open band `4 < 2k < 6` (`k ∈ (2, 3)`),
    `selectOpenBox` over `A.Q` returns the exact rational midpoint `ks 0 = 5/2` inside `(2, 3)`,
    whereas no integer `k` satisfies `4 < 2k < 6`. -/
theorem odd_width_no_int_midpoint (A : Axis) :
    let W : RationalBox 1 := fun _ => ⟨2, 1, by decide, 3, 1, by decide⟩
    (∃ ks : Fin 1 → A.Q.V,
      evalPieces A.Q (selectOpenBox 1 [[]] W) (fun _ => A.Q.cast 0) = some ks ∧
      ks 0 = A.Q.divide 2 (A.Q.cast 5) ∧
      W.mem A.Q ks) ∧
    (¬ ∃ k : Int, 4 < 2 * k ∧ 2 * k < 6) := by
  intro W
  have h2 : (0 : Int) < 2 := by decide
  have hdiv1 (x : A.Q.V) : A.Q.divide 1 x = x := by
    rw [← A.Q.mul_one (A.Q.divide 1 x), A.Q.divisible (by decide)]
  constructor
  · have hmem : ∃ ks : Fin 1 → A.Q.V,
        DNF.holds A.Q (pushMany ks (fun _ => A.Q.cast 0)) [[]] ∧ W.mem A.Q ks := by
      refine ⟨fun _ => A.Q.divide 2 (A.Q.cast 5), ⟨[], List.mem_cons_self, Cell.holds_nil _ _⟩, ?_⟩
      intro _
      constructor
      · intro bad
        have hs := (A.Q.scale h2 _ _).mpr bad
        change A.Q.le (A.Q.mul 2 (A.Q.divide 2 (A.Q.cast 5))) (A.Q.mul 2 (A.Q.divide 1 (A.Q.cast 2))) at hs
        rw [A.Q.divisible h2, hdiv1, A.Q.mul_cast, A.Q.cast_le] at hs
        omega
      · intro bad
        have hs := (A.Q.scale h2 _ _).mpr bad
        change A.Q.le (A.Q.mul 2 (A.Q.divide 1 (A.Q.cast 3))) (A.Q.mul 2 (A.Q.divide 2 (A.Q.cast 5))) at hs
        rw [A.Q.divisible h2, hdiv1, A.Q.mul_cast, A.Q.cast_le] at hs
        omega
    obtain ⟨ks, hks⟩ := (selectOpenBox_some_iff A.Q (fun _ => A.Q.cast 0) 1 [[]] W).mpr hmem
    obtain ⟨p, hp, _, heq⟩ := evalPieces_mem_of_some hks
    have hval : ks 0 = A.Q.divide 2 (A.Q.cast 5) := by
      -- `selectOpenBox 1 [[]] W` contains a single piece whose midpoint expression evaluates to 5/2.
      have hp' : p ∈ selectCell 1 W.atoms := by
        simpa [selectOpenBox, selectDNF, intersectBox] using hp
      have hlo : lowers W.atoms = [⟨.scale (-1) (.var 0), -2, true⟩] := rfl
      have hup : uppers W.atoms = [⟨.scale 1 (.var 0), 3, true⟩] := rfl
      have hstep : pieces1 W.atoms =
          [(project1 W.atoms ++ firstMaxGuard (lowers W.atoms) ⟨0, by simp [hlo]⟩ ++
              firstMinGuard (uppers W.atoms) ⟨0, by simp [hup]⟩,
            (Affine.ofEndpoint (.scale (-1) (.var 0)) (-2)).midpoint
              (Affine.ofEndpoint (.scale 1 (.var 0)) 3))] := rfl
      simp only [selectCell, hstep, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.mem_singleton] at hp'
      rw [heq, hp']
      change (((Affine.ofEndpoint (.scale (-1) (.var 0)) (-2)).midpoint
        (Affine.ofEndpoint (.scale 1 (.var 0)) 3)).substMany Fin.elim0).eval A.Q (fun _ => A.Q.cast 0) =
        A.Q.divide 2 (A.Q.cast 5)
      rw [Affine.eval_substMany]
      apply Affine.scale_eq h2
      rw [Affine.mul_midpoint, Affine.eval_ofEndpoint, Affine.eval_ofEndpoint, A.Q.divisible h2]
      change A.Q.add (A.Q.divide 1 (A.Q.add (A.Q.mul (-1) (A.Q.cast 0)) (A.Q.cast 2)))
        (A.Q.divide 1 (A.Q.add (A.Q.mul (-1) (A.Q.mul 1 (A.Q.cast 0))) (A.Q.cast 3))) = A.Q.cast 5
      rw [hdiv1, hdiv1, A.Q.mul_cast, A.Q.mul_cast, Int.mul_zero, Int.mul_zero,
        A.Q.mul_cast, Int.mul_zero, A.Q.zero_left, A.Q.zero_left, A.Q.cast_add]
      rfl
    exact ⟨ks, hks, hval, (selectOpenBox_sound A.Q (fun _ => A.Q.cast 0) 1 [[]] W hks).2⟩
  · rintro ⟨k, h1, h2⟩; omega

/-- Piecewise necessity on a single convex cell and one rational open box:
    on `[0, 1]²`, the convex cell `max(0, x + y - 1) ≤ k ≤ min(x, y)` inside `(-1, 2)`
    forces `k(0,0) = k(1,0) = k(0,1) = 0` and `k(1,1) = 1`, which no single affine
    function `f(x, y) = a*x + b*y + c` satisfies because `f(0,0) + f(1,1) = f(1,0) + f(0,1)`. -/
theorem single_affine_insufficient (A : Axis) (f : A.V → A.V → A.V)
    (haff : A.add (f (A.cast 0) (A.cast 0)) (f (A.cast 1) (A.cast 1)) =
      A.add (f (A.cast 1) (A.cast 0)) (f (A.cast 0) (A.cast 1)))
    (hcell : ∀ x y : A.V, A.le (A.cast 0) x → A.le x (A.cast 1) →
      A.le (A.cast 0) y → A.le y (A.cast 1) →
      A.le (A.cast 0) (f x y) ∧
      A.le (A.add (A.add x y) (A.cast (-1))) (f x y) ∧
      A.le (f x y) x ∧ A.le (f x y) y) : False := by
  have h01 : A.le (A.cast 0) (A.cast 1) := (A.cast_le 0 1).mpr (by decide)
  have c00 := hcell (A.cast 0) (A.cast 0) (A.refl _) h01 (A.refl _) h01
  have c10 := hcell (A.cast 1) (A.cast 0) h01 (A.refl _) (A.refl _) h01
  have c01 := hcell (A.cast 0) (A.cast 1) (A.refl _) h01 h01 (A.refl _)
  have c11 := hcell (A.cast 1) (A.cast 1) h01 (A.refl _) h01 (A.refl _)
  have e00 : f (A.cast 0) (A.cast 0) = A.cast 0 := A.antisymm c00.2.2.1 c00.1
  have e10 : f (A.cast 1) (A.cast 0) = A.cast 0 := A.antisymm c10.2.2.2 c10.1
  have e01 : f (A.cast 0) (A.cast 1) = A.cast 0 := A.antisymm c01.2.2.1 c01.1
  have h11lo : A.le (A.cast 1) (f (A.cast 1) (A.cast 1)) := by
    have h := c11.2.1
    rw [A.cast_add, A.cast_add] at h
    exact h
  have e11 : f (A.cast 1) (A.cast 1) = A.cast 1 := A.antisymm c11.2.2.1 h11lo
  rw [e00, e10, e01, e11, A.cast_add, A.cast_add] at haff
  change A.cast 1 = A.cast 0 at haff
  have hle : (1 : Int) ≤ 0 := (A.cast_le 1 0).mp (by rw [haff]; exact A.refl _)
  omega

end InvarGenT.Uniform
