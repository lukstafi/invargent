import InvarGenT.Rational.Linear
import InvarGenT.Rational.Subsort

namespace InvarGenT.Uniform
open InvarGenT.Rational

/-- Prepend a head element to a finite tuple. -/
def finCons {X : Type} {d : Nat} (x : X) (xs : Fin d → X) : Fin (d + 1) → X
  | ⟨0, _⟩ => x
  | ⟨n + 1, h⟩ => xs ⟨n, Nat.lt_of_succ_lt_succ h⟩

/-- Prepend a finite tuple of coordinates at de Bruijn slots `0 .. d - 1`,
    shifting the remaining environment `ρ` by `d`. -/
def pushMany {X : Type} : {d : Nat} → (Fin d → X) → (Nat → X) → Nat → X
  | 0, _, ρ => ρ
  | _ + 1, ks, ρ => push (ks 0) (pushMany (fun i => ks i.succ) ρ)

theorem pushMany_finCons {X : Type} {d : Nat} (x : X) (xs : Fin d → X) (ρ : Nat → X) :
    pushMany (finCons x xs) ρ = push x (pushMany xs ρ) := rfl

theorem pushMany_lt {X : Type} : {d : Nat} → (ks : Fin d → X) → (ρ : Nat → X) →
    {n : Nat} → (h : n < d) → pushMany ks ρ n = ks ⟨n, h⟩
  | 0, _, _, _, h => nomatch h
  | _ + 1, _, _, 0, _ => rfl
  | _ + 1, ks, ρ, _ + 1, h => pushMany_lt (fun i => ks i.succ) ρ (Nat.lt_of_succ_lt_succ h)

theorem pushMany_ge {X : Type} : {d : Nat} → (ks : Fin d → X) → (ρ : Nat → X) →
    {n : Nat} → (h : d ≤ n) → pushMany ks ρ n = ρ (n - d)
  | 0, _, _, _, _ => rfl
  | d + 1, _, _, 0, h => nomatch h
  | d + 1, ks, ρ, n + 1, h => by
      change pushMany (fun i => ks i.succ) ρ n = ρ ((n + 1) - (d + 1))
      rw [Nat.succ_sub_succ]
      exact pushMany_ge (fun i => ks i.succ) ρ (Nat.le_of_succ_le_succ h)

theorem pushMany_comp {X Y : Type} (f : X → Y) : {d : Nat} → (ks : Fin d → X) → (ρ : Nat → X) →
    pushMany (fun i => f (ks i)) (f ∘ ρ) = f ∘ pushMany ks ρ
  | 0, _, _ => rfl
  | _ + 1, ks, ρ => by
      funext n
      cases n with
      | zero => rfl
      | succ m =>
          change pushMany (fun i => f (ks i.succ)) (f ∘ ρ) m =
            f (pushMany (fun i => ks i.succ) ρ m)
          rw [pushMany_comp f (fun i => ks i.succ) ρ]
          rfl

/-- A rational-affine expression `(lin + const) / den` with strictly positive integer denominator.
    `Linear.endpoint` embeds directly via `ofEndpoint`. -/
structure Affine where
  lin : Linear
  const : Int
  den : Int
  den_pos : 0 < den
deriving Repr

namespace Affine

def eval (A : Axis) (ρ : Nat → A.V) (a : Affine) : A.V :=
  A.divide a.den (A.add (a.lin.eval A ρ) (A.cast a.const))

def zero : Affine := ⟨.zero, 0, 1, by decide⟩

def var (n : Nat) : Affine := ⟨.var n, 0, 1, by decide⟩

def rat (n d : Int) (hd : 0 < d) : Affine := ⟨.zero, n, d, hd⟩

/-- Reuse `Linear.endpoint`'s normalized denominator, rest, and offset directly. -/
def ofEndpoint (t : Linear) (c : Int) : Affine :=
  ⟨t.rest, t.offset c, t.denominator, t.positive⟩

def add (a b : Affine) : Affine :=
  ⟨.plus (.scale b.den a.lin) (.scale a.den b.lin),
   b.den * a.const + a.den * b.const,
   a.den * b.den,
   Int.mul_pos a.den_pos b.den_pos⟩

def scale (k : Int) (a : Affine) : Affine :=
  ⟨.scale k a.lin, k * a.const, a.den, a.den_pos⟩

def div2 (a : Affine) : Affine :=
  ⟨a.lin, a.const, 2 * a.den, Int.mul_pos (by decide) a.den_pos⟩

def midpoint (a b : Affine) : Affine := div2 (add a b)

def addOne (a : Affine) : Affine := ⟨a.lin, a.const + a.den, a.den, a.den_pos⟩

def subOne (a : Affine) : Affine := ⟨a.lin, a.const - a.den, a.den, a.den_pos⟩

theorem scale_eq {A : Axis} {d : Int} (hd : 0 < d) {x y : A.V}
    (h : A.mul d x = A.mul d y) : x = y :=
  A.antisymm
    ((A.scale hd x y).mp (by rw [h]; exact A.refl _))
    ((A.scale hd y x).mp (by rw [h]; exact A.refl _))

theorem mul_eval (A : Axis) (ρ : Nat → A.V) (a : Affine) :
    A.mul a.den (a.eval A ρ) = A.add (a.lin.eval A ρ) (A.cast a.const) :=
  A.divisible a.den_pos _

theorem eval_zero (A : Axis) (ρ : Nat → A.V) : zero.eval A ρ = A.cast 0 := by
  apply scale_eq (d := 1) (by decide)
  rw [show zero.eval A ρ = A.divide 1 (A.add (A.cast 0) (A.cast 0)) from rfl,
    A.divisible (by decide), A.mul_one]
  exact A.zero (A.cast 0)

theorem eval_var (A : Axis) (ρ : Nat → A.V) (n : Nat) : (var n).eval A ρ = ρ n := by
  apply scale_eq (d := 1) (by decide)
  rw [show (var n).eval A ρ = A.divide 1 (A.add (ρ n) (A.cast 0)) from rfl,
    A.divisible (by decide), A.mul_one]
  exact A.zero (ρ n)

theorem eval_rat (A : Axis) (ρ : Nat → A.V) (n d : Int) (hd : 0 < d) :
    (rat n d hd).eval A ρ = A.divide d (A.cast n) := by
  apply scale_eq hd
  rw [show (rat n d hd).eval A ρ = A.divide d (A.add (A.cast 0) (A.cast n)) from rfl,
    A.divisible hd, A.divisible hd]
  exact A.zero_left (A.cast n)

theorem eval_ofEndpoint (A : Axis) (ρ : Nat → A.V) (t : Linear) (c : Int) :
    (ofEndpoint t c).eval A ρ = t.endpoint A ρ c := rfl

theorem eval_add (A : Axis) (ρ : Nat → A.V) (a b : Affine) :
    (a.add b).eval A ρ = A.add (a.eval A ρ) (b.eval A ρ) := by
  apply scale_eq (Int.mul_pos a.den_pos b.den_pos)
  change A.mul (a.add b).den ((a.add b).eval A ρ) =
    A.mul (a.den * b.den) (A.add (a.eval A ρ) (b.eval A ρ))
  rw [mul_eval]
  change A.add (A.add (A.mul b.den (a.lin.eval A ρ)) (A.mul a.den (b.lin.eval A ρ)))
    (A.cast (b.den * a.const + a.den * b.const)) =
    A.mul (a.den * b.den) (A.add (a.eval A ρ) (b.eval A ρ))
  rw [A.mul_add, ← A.mul_mul, ← A.mul_mul, A.mul_swap a.den b.den (a.eval A ρ),
    mul_eval, mul_eval, A.mul_add, A.mul_add, A.mul_cast, A.mul_cast,
    A.exchange, A.cast_add]

theorem eval_scale (A : Axis) (ρ : Nat → A.V) (k : Int) (a : Affine) :
    (a.scale k).eval A ρ = A.mul k (a.eval A ρ) := by
  apply scale_eq a.den_pos
  change A.mul (a.scale k).den ((a.scale k).eval A ρ) = A.mul a.den (A.mul k (a.eval A ρ))
  rw [mul_eval]
  change A.add (A.mul k (a.lin.eval A ρ)) (A.cast (k * a.const)) =
    A.mul a.den (A.mul k (a.eval A ρ))
  rw [A.mul_swap, mul_eval, A.mul_add, A.mul_cast]

theorem mul_div2 (A : Axis) (ρ : Nat → A.V) (a : Affine) :
    A.mul 2 ((div2 a).eval A ρ) = a.eval A ρ := by
  apply scale_eq a.den_pos
  rw [A.mul_swap, A.mul_mul]
  change A.mul (div2 a).den ((div2 a).eval A ρ) = A.mul a.den (a.eval A ρ)
  rw [mul_eval, mul_eval]
  rfl

theorem mul_midpoint (A : Axis) (ρ : Nat → A.V) (a b : Affine) :
    A.mul 2 ((a.midpoint b).eval A ρ) = A.add (a.eval A ρ) (b.eval A ρ) := by
  rw [midpoint, mul_div2, eval_add]

theorem eval_addOne (A : Axis) (ρ : Nat → A.V) (a : Affine) :
    a.addOne.eval A ρ = A.add (a.eval A ρ) (A.cast 1) := by
  apply scale_eq a.den_pos
  change A.mul a.addOne.den (a.addOne.eval A ρ) = A.mul a.den (A.add (a.eval A ρ) (A.cast 1))
  rw [mul_eval, A.mul_add, mul_eval, A.mul_cast, Int.mul_one]
  change A.add (a.lin.eval A ρ) (A.cast (a.const + a.den)) =
    A.add (A.add (a.lin.eval A ρ) (A.cast a.const)) (A.cast a.den)
  rw [← A.cast_add, A.assoc]

theorem eval_subOne (A : Axis) (ρ : Nat → A.V) (a : Affine) :
    a.subOne.eval A ρ = A.add (a.eval A ρ) (A.cast (-1)) := by
  apply scale_eq a.den_pos
  change A.mul a.subOne.den (a.subOne.eval A ρ) = A.mul a.den (A.add (a.eval A ρ) (A.cast (-1)))
  rw [mul_eval, A.mul_add, mul_eval, A.mul_cast]
  change A.add (a.lin.eval A ρ) (A.cast (a.const - a.den)) =
    A.add (A.add (a.lin.eval A ρ) (A.cast a.const)) (A.cast (a.den * -1))
  have h : a.const - a.den = a.const + a.den * (-1) := by omega
  rw [h, ← A.cast_add, A.assoc]

private theorem eval_lin_embed (A : Axis) (t : Linear) (ρ : Nat → A.Q.V) :
    t.eval A (A.embed ∘ ρ) = A.embed (t.eval A.Q ρ) := by
  induction t with
  | plus s t ih jh => rw [Linear.eval, ih, jh]; rfl
  | scale k s ih => rw [Linear.eval, ih]; rfl
  | _ => rfl

/-- Evaluating a rational-affine expression at rational inputs yields the embedded rational value. -/
theorem eval_embed (A : Axis) (ρ : Nat → A.Q.V) (a : Affine) :
    a.eval A (A.embed ∘ ρ) = A.embed (a.eval A.Q ρ) := by
  apply scale_eq a.den_pos
  rw [mul_eval, eval_lin_embed]
  have hq := mul_eval A.Q ρ a
  exact (congrArg A.embed hq).symm

private theorem twice (A : Axis) (x : A.V) : A.mul 2 x = A.add x x := by
  simpa [A.mul_one] using A.add_mul 1 1 x

private theorem add_le {A : Axis} {x y z w : A.V}
    (h1 : A.le x y) (h2 : A.le z w) : A.le (A.add x z) (A.add y w) := by
  apply A.trans ((A.translate x y z).mpr h1)
  rw [A.comm y z, A.comm y w]
  exact (A.translate z w y).mpr h2

theorem midpoint_ge_left {A : Axis} {ρ : Nat → A.V} {a b : Affine}
    (h : A.le (a.eval A ρ) (b.eval A ρ)) :
    A.le (a.eval A ρ) ((a.midpoint b).eval A ρ) := by
  rw [← A.scale (show (0 : Int) < 2 by decide), mul_midpoint, twice]
  exact add_le (A.refl _) h

theorem midpoint_le_right {A : Axis} {ρ : Nat → A.V} {a b : Affine}
    (h : A.le (a.eval A ρ) (b.eval A ρ)) :
    A.le ((a.midpoint b).eval A ρ) (b.eval A ρ) := by
  rw [← A.scale (show (0 : Int) < 2 by decide), mul_midpoint, twice]
  exact add_le h (A.refl _)

theorem midpoint_gt_left_of_lt {A : Axis} {ρ : Nat → A.V} {a b : Affine} {x : A.V}
    (h1 : A.le x (a.eval A ρ)) (h2 : ¬ A.le (b.eval A ρ) x) :
    ¬ A.le ((a.midpoint b).eval A ρ) x := by
  intro bad
  have scaled := (A.scale (show (0 : Int) < 2 by decide) _ _).mpr bad
  rw [mul_midpoint, twice] at scaled
  have step := A.trans (add_le h1 (A.refl _)) scaled
  rw [A.comm x (b.eval A ρ), A.translate] at step
  exact h2 step

theorem midpoint_lt_right_of_lt {A : Axis} {ρ : Nat → A.V} {a b : Affine} {y : A.V}
    (h1 : A.le (b.eval A ρ) y) (h2 : ¬ A.le y (a.eval A ρ)) :
    ¬ A.le y ((a.midpoint b).eval A ρ) := by
  intro bad
  have scaled := (A.scale (show (0 : Int) < 2 by decide) _ _).mpr bad
  rw [mul_midpoint, twice] at scaled
  have step := A.trans scaled (add_le (A.refl _) h1)
  rw [A.translate] at step
  exact h2 step

theorem addOne_gt {A : Axis} (ρ : Nat → A.V) (a : Affine) :
    ¬ A.le (a.addOne.eval A ρ) (a.eval A ρ) := by
  rw [eval_addOne]
  intro bad
  have h : A.le (A.add (A.cast 1) (a.eval A ρ)) (A.add (A.cast 0) (a.eval A ρ)) := by
    rw [A.comm (A.cast 1), A.zero_left]; exact bad
  rw [A.translate, A.cast_le] at h
  omega

theorem subOne_lt {A : Axis} (ρ : Nat → A.V) (a : Affine) :
    ¬ A.le (a.eval A ρ) (a.subOne.eval A ρ) := by
  rw [eval_subOne]
  intro bad
  have h : A.le (A.add (A.cast 0) (a.eval A ρ)) (A.add (A.cast (-1)) (a.eval A ρ)) := by
    rw [A.zero_left, A.comm (A.cast (-1))]; exact bad
  rw [A.translate, A.cast_le] at h
  omega

/-- Simultaneous substitution of `d` rational-affine expressions for slots `0 .. d - 1`
    in a homogeneous linear form. -/
def substLinear {d : Nat} (es : Fin d → Affine) : Linear → Affine
  | .zero => zero
  | .var n => if h : n < d then es ⟨n, h⟩ else var (n - d)
  | .plus s t => (substLinear es s).add (substLinear es t)
  | .scale k s => (substLinear es s).scale k

theorem eval_substLinear (A : Axis) (ρ : Nat → A.V) {d : Nat} (es : Fin d → Affine) (t : Linear) :
    (substLinear es t).eval A ρ = t.eval A (pushMany (fun i => (es i).eval A ρ) ρ) := by
  induction t with
  | zero => exact eval_zero A ρ
  | var n =>
      unfold substLinear
      split
      · rename_i h
        exact (pushMany_lt (fun i => (es i).eval A ρ) ρ h).symm
      · rename_i h
        rw [eval_var]
        exact (pushMany_ge (fun i => (es i).eval A ρ) ρ (Nat.le_of_not_lt h)).symm
  | plus s t ih jh => rw [substLinear, eval_add, ih, jh]; rfl
  | scale k s ih => rw [substLinear, eval_scale, ih]; rfl

/-- Simultaneous substitution of `d` rational-affine expressions for slots `0 .. d - 1`
    in a rational-affine expression. -/
def substMany {d : Nat} (es : Fin d → Affine) (a : Affine) : Affine :=
  let s := substLinear es a.lin
  ⟨s.lin, s.const + s.den * a.const, s.den * a.den, Int.mul_pos s.den_pos a.den_pos⟩

theorem eval_substMany (A : Axis) (ρ : Nat → A.V) {d : Nat} (es : Fin d → Affine) (a : Affine) :
    (a.substMany es).eval A ρ = a.eval A (pushMany (fun i => (es i).eval A ρ) ρ) := by
  let s := substLinear es a.lin
  apply scale_eq (Int.mul_pos s.den_pos a.den_pos)
  change A.mul (a.substMany es).den ((a.substMany es).eval A ρ) =
    A.mul (s.den * a.den) (a.eval A (pushMany (fun i => (es i).eval A ρ) ρ))
  rw [mul_eval]
  change A.add (s.lin.eval A ρ) (A.cast (s.const + s.den * a.const)) =
    A.mul (s.den * a.den) (a.eval A (pushMany (fun i => (es i).eval A ρ) ρ))
  rw [← A.mul_mul, mul_eval, A.mul_add, ← eval_substLinear A ρ es a.lin,
    mul_eval, A.mul_cast, ← A.cast_add, A.assoc]

end Affine

/-- A mixed rational-linear inequality atom:
    `strict = false` means `lin ≤ const`; `strict = true` means `lin < const`. -/
structure Atom where
  lin : Linear
  const : Int
  strict : Bool
deriving DecidableEq, Repr

namespace Atom

def holds (A : Axis) (ρ : Nat → A.V) (a : Atom) : Prop :=
  if a.strict then ¬ A.le (A.cast a.const) (a.lin.eval A ρ)
  else A.le (a.lin.eval A ρ) (A.cast a.const)

/-- Compare two `Linear.endpoint`s using `Linear.crossing` with cleared positive denominators. -/
def ofCrossing (s t : Linear) (c d : Int) (strict : Bool) : Atom :=
  ⟨s.crossing t, s.denominator * t.offset d - t.denominator * s.offset c, strict⟩

theorem ofCrossing_holds_false (A : Axis) (ρ : Nat → A.V) (s t : Linear) (c d : Int) :
    (ofCrossing s t c d false).holds A ρ ↔ A.le (s.endpoint A ρ c) (t.endpoint A ρ d) := by
  simp only [holds, ofCrossing, Bool.false_eq_true, ↓reduceIte]
  exact (Linear.compare_endpoints A ρ s t c d).symm

theorem ofCrossing_holds_true (A : Axis) (ρ : Nat → A.V) (s t : Linear) (c d : Int) :
    (ofCrossing s t c d true).holds A ρ ↔ ¬ A.le (t.endpoint A ρ d) (s.endpoint A ρ c) := by
  simp only [holds, ofCrossing, ↓reduceIte]
  apply not_congr
  rw [Linear.compare_endpoints A ρ t s d c]
  have h1 : t.denominator * s.offset c - s.denominator * t.offset d =
      -(s.denominator * t.offset d - t.denominator * s.offset c) := by omega
  have h2 : (t.crossing s).eval A ρ = A.neg ((s.crossing t).eval A ρ) := by
    simp only [Linear.crossing, Linear.eval, Axis.neg, A.mul_add, A.mul_mul]
    rw [show (-1 : Int) * t.denominator = -t.denominator by omega,
      show (-1 : Int) * (-s.denominator) = s.denominator by omega, A.comm]
  rw [h1, h2, ← A.neg_cast, A.reverse]

theorem holds_embed (A : Axis) (ρ : Nat → A.Q.V) (a : Atom) :
    a.holds A (A.embed ∘ ρ) ↔ a.holds A.Q ρ := by
  have hev : a.lin.eval A (A.embed ∘ ρ) = A.embed (a.lin.eval A.Q ρ) := by
    induction a.lin with
    | plus s t ih jh => rw [Linear.eval, ih, jh]; rfl
    | scale k s ih => rw [Linear.eval, ih]; rfl
    | _ => rfl
  unfold holds
  cases a.strict <;> simp [hev] <;> rfl

/-- Simultaneous substitution of `d` rational-affine expressions into an atom. -/
def substMany {d : Nat} (es : Fin d → Affine) (a : Atom) : Atom :=
  let s := Affine.substLinear es a.lin
  ⟨s.lin, s.den * a.const - s.const, a.strict⟩

theorem substMany_holds (A : Axis) (ρ : Nat → A.V) {d : Nat} (es : Fin d → Affine) (a : Atom) :
    (a.substMany es).holds A ρ ↔ a.holds A (pushMany (fun i => (es i).eval A ρ) ρ) := by
  let s := Affine.substLinear es a.lin
  have hlin : a.lin.eval A (pushMany (fun i => (es i).eval A ρ) ρ) = s.eval A ρ :=
    (Affine.eval_substLinear A ρ es a.lin).symm
  have equiv1 : A.le (s.eval A ρ) (A.cast a.const) ↔
      A.le (s.lin.eval A ρ) (A.cast (s.den * a.const - s.const)) := by
    rw [← A.scale s.den_pos, Affine.mul_eval, A.mul_cast, A.shift, A.neg_cast, A.cast_add]
    have h : s.den * a.const + -s.const = s.den * a.const - s.const := by omega
    rw [h]
  have equiv2 : A.le (A.cast a.const) (s.eval A ρ) ↔
      A.le (A.cast (s.den * a.const - s.const)) (s.lin.eval A ρ) := by
    rw [← A.scale s.den_pos, Affine.mul_eval, A.mul_cast, A.shift_right, A.neg_cast, A.cast_add]
    have h : s.den * a.const + -s.const = s.den * a.const - s.const := by omega
    rw [h]
  unfold holds substMany
  cases a.strict
  · simp only [Bool.false_eq_true, ↓reduceIte, hlin, equiv1]; rfl
  · simp only [↓reduceIte, hlin, equiv2]; rfl

end Atom

abbrev Cell := List Atom
abbrev DNF := List Cell

namespace Cell

def holds (A : Axis) (ρ : Nat → A.V) (c : Cell) : Prop :=
  ∀ a ∈ c, a.holds A ρ

theorem holds_nil (A : Axis) (ρ : Nat → A.V) : Cell.holds A ρ [] := by
  intro a ha; cases ha

theorem holds_append {A : Axis} {ρ : Nat → A.V} {c₁ c₂ : Cell} :
    Cell.holds A ρ (c₁ ++ c₂) ↔ Cell.holds A ρ c₁ ∧ Cell.holds A ρ c₂ := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha),
           fun a ha => h a (List.mem_append_right _ ha)⟩
  · rintro ⟨h1, h2⟩ a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha

theorem holds_embed (A : Axis) (ρ : Nat → A.Q.V) (c : Cell) :
    Cell.holds A (A.embed ∘ ρ) c ↔ Cell.holds A.Q ρ c := by
  constructor
  · intro h a ha; exact (Atom.holds_embed A ρ a).mp (h a ha)
  · intro h a ha; exact (Atom.holds_embed A ρ a).mpr (h a ha)

def substMany {d : Nat} (es : Fin d → Affine) (c : Cell) : Cell :=
  c.map (Atom.substMany es)

theorem substMany_holds (A : Axis) (ρ : Nat → A.V) {d : Nat} (es : Fin d → Affine) (c : Cell) :
    Cell.holds A ρ (c.substMany es) ↔ Cell.holds A (pushMany (fun i => (es i).eval A ρ) ρ) c := by
  constructor
  · intro h a ha
    exact (Atom.substMany_holds A ρ es a).mp (h _ (List.mem_map.mpr ⟨a, ha, rfl⟩))
  · intro h a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact (Atom.substMany_holds A ρ es b).mpr (h b hb)

end Cell

namespace DNF

def holds (A : Axis) (ρ : Nat → A.V) (d : DNF) : Prop :=
  ∃ c ∈ d, Cell.holds A ρ c

theorem holds_embed (A : Axis) (ρ : Nat → A.Q.V) (d : DNF) :
    DNF.holds A (A.embed ∘ ρ) d ↔ DNF.holds A.Q ρ d := by
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, (Cell.holds_embed A ρ c).mp h⟩
  · rintro ⟨c, hc, h⟩; exact ⟨c, hc, (Cell.holds_embed A ρ c).mpr h⟩

end DNF

/-! ### One-coordinate mixed weak/strict Fourier–Motzkin elimination via `Rational.Linear` -/

private theorem linear_neg_coeff (s : Linear) : (Linear.scale (-1) s).coeff = -s.coeff := by
  simp [Linear.coeff]

private theorem linear_neg_tail (A : Axis) (ρ : Nat → A.V) (s : Linear) :
    (Linear.scale (-1) s).tail.eval A ρ = A.neg (s.tail.eval A ρ) := by
  simp [Linear.tail, Linear.eval, Axis.neg]

private theorem linear_endpoint_neg (A : Axis) (ρ : Nat → A.V) {s : Linear}
    (hnz : s.coeff ≠ 0) (c : Int) :
    (Linear.scale (-1) s).endpoint A ρ (-c) = s.endpoint A ρ c := by
  have hd : (Linear.scale (-1) s).denominator = s.denominator := by
    unfold Linear.denominator
    rw [linear_neg_coeff]
    have hnz' : -s.coeff ≠ 0 := by omega
    simp [hnz, hnz']
  apply Affine.scale_eq s.positive
  rw [Linear.endpoint, Linear.endpoint, ← hd, A.divisible (Linear.scale (-1) s).positive,
    hd, A.divisible s.positive]
  unfold Linear.rest Linear.offset
  rw [linear_neg_coeff]
  by_cases hneg : s.coeff < 0
  · have hnot : ¬ (-s.coeff < 0) := by omega
    simp only [hneg, hnot, ↓reduceIte, Linear.eval, linear_neg_tail,
      show -(-c) = c by omega]
    rw [← Axis.neg, A.neg_neg]
  · have hlt : -s.coeff < 0 := by omega
    simp only [hneg, hlt, ↓reduceIte, linear_neg_tail, Linear.eval,
      show -(-c) = c by omega]
    rfl

theorem atom_zero_test (A : Axis) (y : A.V) (ρ : Nat → A.V) (a : Atom) (hz : a.lin.coeff = 0) :
    a.holds A (push y ρ) ↔ Atom.holds A ρ ⟨a.lin.tail, a.const, a.strict⟩ := by
  have hev : a.lin.eval A (push y ρ) = a.lin.tail.eval A ρ := by
    rw [a.lin.separate, hz, A.mul_zero, A.zero_left]
  unfold Atom.holds
  simp [hev]

theorem atom_positive_test (A : Axis) (y : A.V) (ρ : Nat → A.V) (a : Atom) (hp : 0 < a.lin.coeff) :
    a.holds A (push y ρ) ↔
      if a.strict then ¬ A.le (a.lin.endpoint A ρ a.const) y
      else A.le y (a.lin.endpoint A ρ a.const) := by
  unfold Atom.holds
  cases a.strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Linear.positive_test hp y ρ a.const
  · simp only [↓reduceIte]
    apply not_congr
    have hrev : A.le (A.cast a.const) (a.lin.eval A (push y ρ)) ↔
        A.le ((Linear.scale (-1) a.lin).eval A (push y ρ)) (A.cast (-a.const)) := by
      rw [Linear.eval, ← Axis.neg, ← A.neg_cast, A.reverse]
    rw [hrev, Linear.negative_test (s := Linear.scale (-1) a.lin) (by rw [linear_neg_coeff]; omega),
      linear_endpoint_neg A ρ (by omega)]

theorem atom_negative_test (A : Axis) (y : A.V) (ρ : Nat → A.V) (a : Atom) (hn : a.lin.coeff < 0) :
    a.holds A (push y ρ) ↔
      if a.strict then ¬ A.le y (a.lin.endpoint A ρ a.const)
      else A.le (a.lin.endpoint A ρ a.const) y := by
  unfold Atom.holds
  cases a.strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Linear.negative_test hn y ρ a.const
  · simp only [↓reduceIte]
    apply not_congr
    have hrev : A.le (A.cast a.const) (a.lin.eval A (push y ρ)) ↔
        A.le ((Linear.scale (-1) a.lin).eval A (push y ρ)) (A.cast (-a.const)) := by
      rw [Linear.eval, ← Axis.neg, ← A.neg_cast, A.reverse]
    rw [hrev, Linear.positive_test (s := Linear.scale (-1) a.lin) (by rw [linear_neg_coeff]; omega),
      linear_endpoint_neg A ρ (by omega)]

def sides (cell : Cell) : Cell :=
  cell.filterMap fun a => if a.lin.coeff = 0 then some ⟨a.lin.tail, a.const, a.strict⟩ else none

def lowers (cell : Cell) : List Atom :=
  cell.filter fun a => decide (a.lin.coeff < 0)

def uppers (cell : Cell) : List Atom :=
  cell.filter fun a => decide (0 < a.lin.coeff)

def pairAtom (lo hi : Atom) : Atom :=
  Atom.ofCrossing lo.lin hi.lin lo.const hi.const (lo.strict || hi.strict)

/-- One-coordinate Fourier–Motzkin projection for mixed weak and strict inequalities. -/
def project1 (cell : Cell) : Cell :=
  sides cell ++ (lowers cell).flatMap (fun lo => (uppers cell).map (pairAtom lo))

/-- Projecting a weak-only (closed polyhedral) cell introduces no strict inequalities. -/
theorem project1_weak_only (cell : Cell) (hweak : ∀ a ∈ cell, a.strict = false) :
    ∀ a ∈ project1 cell, a.strict = false := by
  intro a ha
  rcases List.mem_append.mp ha with hs | hp
  · unfold sides at hs
    obtain ⟨b, hb, hmap⟩ := List.mem_filterMap.mp hs
    split at hmap
    · injection hmap with eq
      rw [← eq]
      exact hweak b hb
    · cases hmap
  · obtain ⟨lo, hlo, hrest⟩ := List.mem_flatMap.mp hp
    obtain ⟨hi, hhi, rfl⟩ := List.mem_map.mp hrest
    have hlo' : lo ∈ cell := (List.mem_filter.mp hlo).1
    have hhi' : hi ∈ cell := (List.mem_filter.mp hhi).1
    simp [pairAtom, Atom.ofCrossing, hweak lo hlo', hweak hi hhi']

def projectMany : Nat → Cell → Cell
  | 0, cell => cell
  | d + 1, cell => projectMany d (project1 cell)

theorem projectMany_weak_only : ∀ (d : Nat) (cell : Cell),
    (∀ a ∈ cell, a.strict = false) → ∀ a ∈ projectMany d cell, a.strict = false
  | 0, _, hweak => hweak
  | d + 1, cell, hweak => projectMany_weak_only d (project1 cell) (project1_weak_only cell hweak)

/-! ### Index-ordered tie-breaking guards for disjoint piecewise selection -/

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  exact ⟨i.val, by simp [i.isLt], by simp⟩

/-- Guard asserting that `ls[i]` is the first maximizer among `ls`:
    strictly greater than all earlier elements and at least all later elements. -/
def firstMaxGuard (ls : List Atom) (i : Fin ls.length) : Cell :=
  let lo := ls[i]
  (List.finRange ls.length).filterMap fun j =>
    let l' := ls[j]
    if j.val < i.val then some (Atom.ofCrossing l'.lin lo.lin l'.const lo.const true)
    else if i.val < j.val then some (Atom.ofCrossing l'.lin lo.lin l'.const lo.const false)
    else none

/-- Guard asserting that `us[i]` is the first minimizer among `us`:
    strictly smaller than all earlier elements and at most all later elements. -/
def firstMinGuard (us : List Atom) (i : Fin us.length) : Cell :=
  let hi := us[i]
  (List.finRange us.length).filterMap fun j =>
    let u' := us[j]
    if j.val < i.val then some (Atom.ofCrossing hi.lin u'.lin hi.const u'.const true)
    else if i.val < j.val then some (Atom.ofCrossing hi.lin u'.lin hi.const u'.const false)
    else none

private theorem mem_firstMax_lt {ls : List Atom} {i j : Fin ls.length} (hlt : j.val < i.val) :
    Atom.ofCrossing ls[j].lin ls[i].lin ls[j].const ls[i].const true ∈ firstMaxGuard ls i := by
  unfold firstMaxGuard
  exact List.mem_filterMap.mpr ⟨j, mem_finRange j, by simp [hlt]⟩

private theorem mem_firstMax_gt {ls : List Atom} {i j : Fin ls.length} (hgt : i.val < j.val) :
    Atom.ofCrossing ls[j].lin ls[i].lin ls[j].const ls[i].const false ∈ firstMaxGuard ls i := by
  unfold firstMaxGuard
  have hnot : ¬ (j.val < i.val) := by omega
  exact List.mem_filterMap.mpr ⟨j, mem_finRange j, by simp [hnot, hgt]⟩

private theorem mem_firstMin_lt {us : List Atom} {i j : Fin us.length} (hlt : j.val < i.val) :
    Atom.ofCrossing us[i].lin us[j].lin us[i].const us[j].const true ∈ firstMinGuard us i := by
  unfold firstMinGuard
  exact List.mem_filterMap.mpr ⟨j, mem_finRange j, by simp [hlt]⟩

private theorem mem_firstMin_gt {us : List Atom} {i j : Fin us.length} (hgt : i.val < j.val) :
    Atom.ofCrossing us[i].lin us[j].lin us[i].const us[j].const false ∈ firstMinGuard us i := by
  unfold firstMinGuard
  have hnot : ¬ (j.val < i.val) := by omega
  exact List.mem_filterMap.mpr ⟨j, mem_finRange j, by simp [hnot, hgt]⟩

private theorem firstMax_ge {A : Axis} {ρ : Nat → A.V} {ls : List Atom} {i : Fin ls.length}
    (hg : Cell.holds A ρ (firstMaxGuard ls i)) (l' : Atom) (hl' : l' ∈ ls) :
    A.le (l'.lin.endpoint A ρ l'.const) (ls[i].lin.endpoint A ρ ls[i].const) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
  let jf : Fin ls.length := ⟨j, hj⟩
  by_cases hlt : jf.val < i.val
  · exact A.strict_of_not ((Atom.ofCrossing_holds_true A ρ _ _ _ _).mp
      (hg _ (mem_firstMax_lt hlt)))
  · by_cases hgt : i.val < jf.val
    · exact (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp (hg _ (mem_firstMax_gt hgt))
    · have heq : j = i.val := by
        change ¬ (j < i.val) at hlt
        change ¬ (i.val < j) at hgt
        omega
      have hget : ls[j] = ls[i] := by simp [heq]
      rw [hget]
      exact A.refl _

private theorem firstMin_le {A : Axis} {ρ : Nat → A.V} {us : List Atom} {i : Fin us.length}
    (hg : Cell.holds A ρ (firstMinGuard us i)) (u' : Atom) (hu' : u' ∈ us) :
    A.le (us[i].lin.endpoint A ρ us[i].const) (u'.lin.endpoint A ρ u'.const) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu'
  let jf : Fin us.length := ⟨j, hj⟩
  by_cases hlt : jf.val < i.val
  · exact A.strict_of_not ((Atom.ofCrossing_holds_true A ρ _ _ _ _).mp
      (hg _ (mem_firstMin_lt hlt)))
  · by_cases hgt : i.val < jf.val
    · exact (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp (hg _ (mem_firstMin_gt hgt))
    · have heq : j = i.val := by
        change ¬ (j < i.val) at hlt
        change ¬ (i.val < j) at hgt
        omega
      have hget : us[j] = us[i] := by simp [heq]
      rw [hget]
      exact A.refl _

private theorem firstMax_unique {A : Axis} {ρ : Nat → A.V} {ls : List Atom}
    {i₁ i₂ : Fin ls.length}
    (g₁ : Cell.holds A ρ (firstMaxGuard ls i₁))
    (g₂ : Cell.holds A ρ (firstMaxGuard ls i₂)) : i₁ = i₂ := by
  by_cases hlt : i₁.val < i₂.val
  · have hs := (Atom.ofCrossing_holds_true A ρ _ _ _ _).mp (g₂ _ (mem_firstMax_lt hlt))
    have hw := (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp (g₁ _ (mem_firstMax_gt hlt))
    exact (hs hw).elim
  · by_cases hgt : i₂.val < i₁.val
    · have hs := (Atom.ofCrossing_holds_true A ρ _ _ _ _).mp (g₁ _ (mem_firstMax_lt hgt))
      have hw := (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp (g₂ _ (mem_firstMax_gt hgt))
      exact (hs hw).elim
    · exact Fin.ext (by omega)

private theorem firstMin_unique {A : Axis} {ρ : Nat → A.V} {us : List Atom}
    {i₁ i₂ : Fin us.length}
    (g₁ : Cell.holds A ρ (firstMinGuard us i₁))
    (g₂ : Cell.holds A ρ (firstMinGuard us i₂)) : i₁ = i₂ := by
  by_cases hlt : i₁.val < i₂.val
  · have hs := (Atom.ofCrossing_holds_true A ρ _ _ _ _).mp (g₂ _ (mem_firstMin_lt hlt))
    have hw := (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp (g₁ _ (mem_firstMin_gt hlt))
    exact (hs hw).elim
  · by_cases hgt : i₂.val < i₁.val
    · have hs := (Atom.ofCrossing_holds_true A ρ _ _ _ _).mp (g₁ _ (mem_firstMin_lt hgt))
      have hw := (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp (g₂ _ (mem_firstMin_gt hgt))
      exact (hs hw).elim
    · exact Fin.ext (by omega)

private theorem exists_first_extremal {α : Type} (R : α → α → Prop)
    (trans : ∀ {x y z}, R x y → R y z → R x z)
    (total : ∀ x y, R x y ∨ R y x) (xs : List α) (hne : xs ≠ []) :
    ∃ i : Fin xs.length,
      (∀ j : Fin xs.length, j.val < i.val → ¬ R xs[i] xs[j]) ∧
      (∀ j : Fin xs.length, i.val < j.val → R xs[j] xs[i]) := by
  induction xs with
  | nil => exact (hne rfl).elim
  | cons x rest ih =>
    cases rest with
    | nil =>
      refine ⟨⟨0, by simp⟩, ?_, ?_⟩
      · intro j hlt; simp at hlt
      · intro j hgt; have hj := j.isLt; simp only [List.length_singleton] at hj; change 0 < j.val at hgt; omega
    | cons y ys =>
      obtain ⟨k, hlt, hgt⟩ := ih (by simp)
      by_cases hwin : R (y :: ys)[k] x
      · refine ⟨⟨0, by simp⟩, ?_, ?_⟩
        · intro j h; simp at h
        · intro j hpos
          cases j with
          | mk jv hj =>
            cases jv with
            | zero => simp at hpos
            | succ m =>
              have hm : m < (y :: ys).length := Nat.lt_of_succ_lt_succ hj
              let mf : Fin (y :: ys).length := ⟨m, hm⟩
              change R (y :: ys)[mf] x
              by_cases hmk : mf.val < k.val
              · exact trans ((total _ _).resolve_right (hlt mf hmk)) hwin
              · by_cases hkm : k.val < mf.val
                · exact trans (hgt mf hkm) hwin
                · have heq : mf = k := Fin.ext (by omega)
                  have hget : (y :: ys)[mf] = (y :: ys)[k] := by simp [heq]
                  rw [hget]
                  exact hwin
      · refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ?_, ?_⟩
        · intro j hlt'
          cases j with
          | mk jv hj =>
            cases jv with
            | zero => exact hwin
            | succ m =>
                exact hlt ⟨m, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hlt')
        · intro j hgt'
          cases j with
          | mk jv hj =>
            cases jv with
            | zero => simp at hgt'
            | succ m =>
                exact hgt ⟨m, Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hgt')

private theorem exists_firstMax (A : Axis) (ρ : Nat → A.V) (ls : List Atom) (hne : ls ≠ []) :
    ∃ i : Fin ls.length, Cell.holds A ρ (firstMaxGuard ls i) := by
  obtain ⟨i, hlt, hgt⟩ := exists_first_extremal
    (fun a b : Atom => A.le (a.lin.endpoint A ρ a.const) (b.lin.endpoint A ρ b.const))
    (fun h1 h2 => A.trans h1 h2) (fun _ _ => A.total _ _) ls hne
  refine ⟨i, ?_⟩
  intro atom hatom
  unfold firstMaxGuard at hatom
  obtain ⟨j, _, hmap⟩ := List.mem_filterMap.mp hatom
  split at hmap
  · rename_i hji
    injection hmap with eq
    rw [← eq]
    exact (Atom.ofCrossing_holds_true A ρ _ _ _ _).mpr (hlt j hji)
  · split at hmap
    · rename_i _ hij
      injection hmap with eq
      rw [← eq]
      exact (Atom.ofCrossing_holds_false A ρ _ _ _ _).mpr (hgt j hij)
    · cases hmap

private theorem exists_firstMin (A : Axis) (ρ : Nat → A.V) (us : List Atom) (hne : us ≠ []) :
    ∃ i : Fin us.length, Cell.holds A ρ (firstMinGuard us i) := by
  obtain ⟨i, hlt, hgt⟩ := exists_first_extremal
    (fun a b : Atom => A.le (b.lin.endpoint A ρ b.const) (a.lin.endpoint A ρ a.const))
    (fun h1 h2 => A.trans h2 h1) (fun _ _ => A.total _ _) us hne
  refine ⟨i, ?_⟩
  intro atom hatom
  unfold firstMinGuard at hatom
  obtain ⟨j, _, hmap⟩ := List.mem_filterMap.mp hatom
  split at hmap
  · rename_i hji
    injection hmap with eq
    rw [← eq]
    exact (Atom.ofCrossing_holds_true A ρ _ _ _ _).mpr (hlt j hji)
  · split at hmap
    · rename_i _ hij
      injection hmap with eq
      rw [← eq]
      exact (Atom.ofCrossing_holds_false A ρ _ _ _ _).mpr (hgt j hij)
    · cases hmap

/-! ### One-step piecewise rational-affine reconstruction -/

/-- Pairwise disjointness of piece domains at a valuation `ρ`. -/
def PairwiseDisjoint {α : Type} (A : Axis) (ρ : Nat → A.V) (ps : List (Cell × α)) : Prop :=
  ps.Pairwise fun p q => ¬ (Cell.holds A ρ p.1 ∧ Cell.holds A ρ q.1)

def pieces1Aux (proj : Cell) (ls us : List Atom) : List (Cell × Affine) :=
  match ls, us with
  | [], [] => [(proj, Affine.zero)]
  | _ :: _, [] =>
      (List.finRange ls.length).map fun i =>
        (proj ++ firstMaxGuard ls i, (Affine.ofEndpoint ls[i].lin ls[i].const).addOne)
  | [], _ :: _ =>
      (List.finRange us.length).map fun j =>
        (proj ++ firstMinGuard us j, (Affine.ofEndpoint us[j].lin us[j].const).subOne)
  | _ :: _, _ :: _ =>
      (List.finRange ls.length).flatMap fun i =>
        (List.finRange us.length).map fun j =>
          (proj ++ firstMaxGuard ls i ++ firstMinGuard us j,
           (Affine.ofEndpoint ls[i].lin ls[i].const).midpoint
             (Affine.ofEndpoint us[j].lin us[j].const))

/-- One-coordinate piecewise rational-affine selector with pairwise-disjoint domains.
    Both lists nonempty uses the midpoint `(L* + U*) / 2`, which strictly clears every
    strict bound even when weak endpoints coincide (`L* = U*`). -/
def pieces1 (cell : Cell) : List (Cell × Affine) :=
  pieces1Aux (project1 cell) (lowers cell) (uppers cell)

private theorem pairAtom_mem {cell : Cell} {lo hi : Atom}
    (hlo : lo ∈ lowers cell) (hhi : hi ∈ uppers cell) :
    pairAtom lo hi ∈ project1 cell :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨lo, hlo, List.mem_map.mpr ⟨hi, hhi, rfl⟩⟩)

private theorem pieces1Aux_sound (A : Axis) (ρ : Nat → A.V) (cell : Cell)
    (ls us : List Atom) (hls : lowers cell = ls) (hus : uppers cell = us) :
    ∀ p ∈ pieces1Aux (project1 cell) ls us,
      Cell.holds A ρ p.1 → Cell.holds A (push (p.2.eval A ρ) ρ) cell := by
  intro p hp hdom a ha
  have checkSide : ∀ (hproj : Cell.holds A ρ (project1 cell)), a.lin.coeff = 0 →
      ∀ y, a.holds A (push y ρ) := by
    intro hproj hz y
    rw [atom_zero_test A y ρ a hz]
    apply hproj
    apply List.mem_append_left
    unfold sides
    exact List.mem_filterMap.mpr ⟨a, ha, by simp [hz]⟩
  cases ls with
  | nil =>
    cases us with
    | nil =>
      simp only [pieces1Aux, List.mem_singleton] at hp
      subst hp
      by_cases hz : a.lin.coeff = 0
      · exact checkSide hdom hz _
      · by_cases hneg : a.lin.coeff < 0
        · have hmem : a ∈ lowers cell := List.mem_filter.mpr ⟨ha, decide_eq_true hneg⟩
          rw [hls] at hmem; cases hmem
        · have hpos : 0 < a.lin.coeff := by omega
          have hmem : a ∈ uppers cell := List.mem_filter.mpr ⟨ha, decide_eq_true hpos⟩
          rw [hus] at hmem; cases hmem
    | cons u us' =>
      simp only [pieces1Aux] at hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hproj, hmin⟩ := Cell.holds_append.mp hdom
      by_cases hz : a.lin.coeff = 0
      · exact checkSide hproj hz _
      · by_cases hneg : a.lin.coeff < 0
        · have hmem : a ∈ lowers cell := List.mem_filter.mpr ⟨ha, decide_eq_true hneg⟩
          rw [hls] at hmem; cases hmem
        · have hpos : 0 < a.lin.coeff := by omega
          have hmem : a ∈ u :: us' := hus ▸ List.mem_filter.mpr ⟨ha, decide_eq_true hpos⟩
          have hle := firstMin_le hmin a hmem
          have hlt := Affine.subOne_lt ρ (Affine.ofEndpoint (u :: us')[j].lin (u :: us')[j].const)
          rw [Affine.eval_ofEndpoint] at hlt
          rw [atom_positive_test A _ ρ a hpos]
          cases a.strict
          · exact A.trans (A.strict_of_not hlt) hle
          · exact A.strict_right hlt hle
  | cons l ls' =>
    cases us with
    | nil =>
      simp only [pieces1Aux] at hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hproj, hmax⟩ := Cell.holds_append.mp hdom
      by_cases hz : a.lin.coeff = 0
      · exact checkSide hproj hz _
      · by_cases hneg : a.lin.coeff < 0
        · have hmem : a ∈ l :: ls' := hls ▸ List.mem_filter.mpr ⟨ha, decide_eq_true hneg⟩
          have hle := firstMax_ge hmax a hmem
          have hgt := Affine.addOne_gt ρ (Affine.ofEndpoint (l :: ls')[i].lin (l :: ls')[i].const)
          rw [Affine.eval_ofEndpoint] at hgt
          rw [atom_negative_test A _ ρ a hneg]
          cases a.strict
          · exact A.trans hle (A.strict_of_not hgt)
          · exact A.strict_left hle hgt
        · have hpos : 0 < a.lin.coeff := by omega
          have hmem : a ∈ uppers cell := List.mem_filter.mpr ⟨ha, decide_eq_true hpos⟩
          rw [hus] at hmem; cases hmem
    | cons u us' =>
      simp only [pieces1Aux] at hp
      obtain ⟨i, _, hrest⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hrest
      obtain ⟨hdom1, hmin⟩ := Cell.holds_append.mp hdom
      obtain ⟨hproj, hmax⟩ := Cell.holds_append.mp hdom1
      let lo := (l :: ls')[i]
      let up := (u :: us')[j]
      have hlo_mem : lo ∈ lowers cell := hls.symm ▸ List.getElem_mem i.isLt
      have hup_mem : up ∈ uppers cell := hus.symm ▸ List.getElem_mem j.isLt
      have hlu_pair := hproj _ (pairAtom_mem hlo_mem hup_mem)
      have hlu_le : A.le (lo.lin.endpoint A ρ lo.const) (up.lin.endpoint A ρ up.const) := by
        unfold pairAtom at hlu_pair
        cases hs : (lo.strict || up.strict)
        · rw [hs] at hlu_pair
          exact (Atom.ofCrossing_holds_false A ρ _ _ _ _).mp hlu_pair
        · rw [hs] at hlu_pair
          exact A.strict_of_not ((Atom.ofCrossing_holds_true A ρ _ _ _ _).mp hlu_pair)
      by_cases hz : a.lin.coeff = 0
      · exact checkSide hproj hz _
      · by_cases hneg : a.lin.coeff < 0
        · have hmem : a ∈ l :: ls' := hls ▸ List.mem_filter.mpr ⟨ha, decide_eq_true hneg⟩
          have ha_le_lo := firstMax_ge hmax a hmem
          rw [atom_negative_test A _ ρ a hneg]
          cases hstr : a.strict
          · exact A.trans ha_le_lo (Affine.midpoint_ge_left (a := Affine.ofEndpoint lo.lin lo.const)
              (b := Affine.ofEndpoint up.lin up.const) hlu_le)
          · have ha_mem : a ∈ lowers cell := hls.symm ▸ hmem
            have hp_au := hproj _ (pairAtom_mem ha_mem hup_mem)
            unfold pairAtom at hp_au
            rw [hstr, Bool.true_or] at hp_au
            have ha_lt_up := (Atom.ofCrossing_holds_true A ρ _ _ _ _).mp hp_au
            exact Affine.midpoint_gt_left_of_lt (a := Affine.ofEndpoint lo.lin lo.const)
              (b := Affine.ofEndpoint up.lin up.const) ha_le_lo ha_lt_up
        · have hpos : 0 < a.lin.coeff := by omega
          have hmem : a ∈ u :: us' := hus ▸ List.mem_filter.mpr ⟨ha, decide_eq_true hpos⟩
          have hup_le_a := firstMin_le hmin a hmem
          rw [atom_positive_test A _ ρ a hpos]
          cases hstr : a.strict
          · exact A.trans (Affine.midpoint_le_right (a := Affine.ofEndpoint lo.lin lo.const)
              (b := Affine.ofEndpoint up.lin up.const) hlu_le) hup_le_a
          · have ha_mem : a ∈ uppers cell := hus.symm ▸ hmem
            have hp_la := hproj _ (pairAtom_mem hlo_mem ha_mem)
            unfold pairAtom at hp_la
            rw [hstr, Bool.or_true] at hp_la
            have hlo_lt_a := (Atom.ofCrossing_holds_true A ρ _ _ _ _).mp hp_la
            exact Affine.midpoint_lt_right_of_lt (a := Affine.ofEndpoint lo.lin lo.const)
              (b := Affine.ofEndpoint up.lin up.const) hup_le_a hlo_lt_a

theorem pieces1_sound (A : Axis) (ρ : Nat → A.V) (cell : Cell) :
    ∀ p ∈ pieces1 cell, Cell.holds A ρ p.1 → Cell.holds A (push (p.2.eval A ρ) ρ) cell :=
  pieces1Aux_sound A ρ cell (lowers cell) (uppers cell) rfl rfl

private theorem pieces1Aux_complete (A : Axis) (ρ : Nat → A.V) (proj : Cell)
    (ls us : List Atom) (hproj : Cell.holds A ρ proj) :
    ∃ p ∈ pieces1Aux proj ls us, Cell.holds A ρ p.1 := by
  cases ls with
  | nil =>
    cases us with
    | nil => exact ⟨(proj, Affine.zero), List.mem_singleton.mpr rfl, hproj⟩
    | cons u us' =>
      obtain ⟨j, hmin⟩ := exists_firstMin A ρ (u :: us') (by simp)
      exact ⟨_, List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩,
        Cell.holds_append.mpr ⟨hproj, hmin⟩⟩
  | cons l ls' =>
    cases us with
    | nil =>
      obtain ⟨i, hmax⟩ := exists_firstMax A ρ (l :: ls') (by simp)
      exact ⟨_, List.mem_map.mpr ⟨i, mem_finRange i, rfl⟩,
        Cell.holds_append.mpr ⟨hproj, hmax⟩⟩
    | cons u us' =>
      obtain ⟨i, hmax⟩ := exists_firstMax A ρ (l :: ls') (by simp)
      obtain ⟨j, hmin⟩ := exists_firstMin A ρ (u :: us') (by simp)
      exact ⟨_, List.mem_flatMap.mpr ⟨i, mem_finRange i,
        List.mem_map.mpr ⟨j, mem_finRange j, rfl⟩⟩,
        Cell.holds_append.mpr ⟨Cell.holds_append.mpr ⟨hproj, hmax⟩, hmin⟩⟩

theorem pieces1_complete (A : Axis) (ρ : Nat → A.V) (cell : Cell)
    (hproj : Cell.holds A ρ (project1 cell)) :
    ∃ p ∈ pieces1 cell, Cell.holds A ρ p.1 :=
  pieces1Aux_complete A ρ (project1 cell) (lowers cell) (uppers cell) hproj

private theorem finRange_nodup (n : Nat) : (List.finRange n).Pairwise (· ≠ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt heq
  simp only [List.getElem_finRange] at heq
  have : i = j := congrArg Fin.val heq
  omega

private theorem pieces1Aux_disjoint (A : Axis) (ρ : Nat → A.V) (proj : Cell)
    (ls us : List Atom) : PairwiseDisjoint A ρ (pieces1Aux proj ls us) := by
  unfold PairwiseDisjoint
  cases ls with
  | nil =>
    cases us with
    | nil => simp [pieces1Aux]
    | cons u us' =>
      simp only [pieces1Aux]
      rw [List.pairwise_map]
      refine (finRange_nodup _).imp ?_
      intro j₁ j₂ hne ⟨h₁, h₂⟩
      exact hne (firstMin_unique (Cell.holds_append.mp h₁).2 (Cell.holds_append.mp h₂).2)
  | cons l ls' =>
    cases us with
    | nil =>
      simp only [pieces1Aux]
      rw [List.pairwise_map]
      refine (finRange_nodup _).imp ?_
      intro i₁ i₂ hne ⟨h₁, h₂⟩
      exact hne (firstMax_unique (Cell.holds_append.mp h₁).2 (Cell.holds_append.mp h₂).2)
    | cons u us' =>
      simp only [pieces1Aux]
      rw [List.pairwise_flatMap]
      constructor
      · intro i _
        rw [List.pairwise_map]
        refine (finRange_nodup _).imp ?_
        intro j₁ j₂ hne ⟨h₁, h₂⟩
        exact hne (firstMin_unique (Cell.holds_append.mp h₁).2 (Cell.holds_append.mp h₂).2)
      · refine (finRange_nodup _).imp ?_
        intro i₁ i₂ hne p₁ hp₁ p₂ hp₂ ⟨h₁, h₂⟩
        obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp hp₂
        exact hne (firstMax_unique (Cell.holds_append.mp (Cell.holds_append.mp h₁).1).2
          (Cell.holds_append.mp (Cell.holds_append.mp h₂).1).2)

/-- Pairwise disjointness of the piece domains emitted by `pieces1`. -/
theorem pieces1_disjoint (A : Axis) (ρ : Nat → A.V) (cell : Cell) :
    PairwiseDisjoint A ρ (pieces1 cell) :=
  pieces1Aux_disjoint A ρ (project1 cell) (lowers cell) (uppers cell)

/-- Exactness of one-coordinate mixed weak/strict Fourier–Motzkin elimination. -/
theorem project1_iff (A : Axis) (ρ : Nat → A.V) (cell : Cell) :
    (∃ y : A.V, Cell.holds A (push y ρ) cell) ↔ Cell.holds A ρ (project1 cell) := by
  constructor
  · rintro ⟨y, hy⟩ atom hatom
    rcases List.mem_append.mp hatom with hs | hp
    · unfold sides at hs
      obtain ⟨a, ha, hmap⟩ := List.mem_filterMap.mp hs
      split at hmap
      · rename_i hz
        injection hmap with eq
        rw [← eq]
        exact (atom_zero_test A y ρ a hz).mp (hy a ha)
      · cases hmap
    · obtain ⟨lo, hlo, hrest⟩ := List.mem_flatMap.mp hp
      obtain ⟨hi, hhi, rfl⟩ := List.mem_map.mp hrest
      obtain ⟨hlo_mem, hlo_neg⟩ := List.mem_filter.mp hlo
      obtain ⟨hhi_mem, hhi_pos⟩ := List.mem_filter.mp hhi
      have hlo_sat := (atom_negative_test A y ρ lo (of_decide_eq_true hlo_neg)).mp (hy lo hlo_mem)
      have hhi_sat := (atom_positive_test A y ρ hi (of_decide_eq_true hhi_pos)).mp (hy hi hhi_mem)
      unfold pairAtom
      cases hs1 : lo.strict <;> cases hs2 : hi.strict
      · simp only [hs1, hs2, Bool.or_self] at hlo_sat hhi_sat ⊢
        exact (Atom.ofCrossing_holds_false A ρ _ _ _ _).mpr (A.trans hlo_sat hhi_sat)
      · simp only [hs1, hs2, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hlo_sat hhi_sat ⊢
        exact (Atom.ofCrossing_holds_true A ρ _ _ _ _).mpr (A.strict_left hlo_sat hhi_sat)
      · simp only [hs1, hs2, Bool.true_or, Bool.false_eq_true, ↓reduceIte] at hlo_sat hhi_sat ⊢
        exact (Atom.ofCrossing_holds_true A ρ _ _ _ _).mpr (A.strict_right hlo_sat hhi_sat)
      · simp only [hs1, hs2, Bool.true_or, ↓reduceIte] at hlo_sat hhi_sat ⊢
        exact (Atom.ofCrossing_holds_true A ρ _ _ _ _).mpr
          (A.strict_right hlo_sat (A.strict_of_not hhi_sat))
  · intro hproj
    obtain ⟨p, hp, hdom⟩ := pieces1_complete A ρ cell hproj
    exact ⟨p.2.eval A ρ, pieces1_sound A ρ cell p hp hdom⟩

/-! ### Multi-coordinate elimination, back-substitution, and DNF selection -/

abbrev Piece (d : Nat) := Cell × (Fin d → Affine)

/-- Constructive piecewise rational-affine selector for `d` eliminated coordinates
    at slots `0 .. d - 1` of a single mixed weak/strict cell. -/
def selectCell : (d : Nat) → Cell → List (Piece d)
  | 0, cell => [(cell, Fin.elim0)]
  | d + 1, cell =>
      let rest := selectCell d (project1 cell)
      let step := pieces1 cell
      rest.flatMap fun (domRest, valsRest) =>
        step.map fun (dom1, expr1) =>
          (domRest ++ dom1.substMany valsRest,
           finCons (expr1.substMany valsRest) valsRest)

theorem selectCell_sound (A : Axis) (ρ : Nat → A.V) :
    ∀ (d : Nat) (cell : Cell), ∀ p ∈ selectCell d cell,
      Cell.holds A ρ p.1 →
      Cell.holds A (pushMany (fun i => (p.2 i).eval A ρ) ρ) cell
  | 0, cell, p, hp, hdom => by
      simp only [selectCell, List.mem_singleton] at hp
      subst hp
      exact hdom
  | d + 1, cell, p, hp, hdom => by
      simp only [selectCell, List.mem_flatMap, List.mem_map] at hp
      obtain ⟨⟨domRest, valsRest⟩, _, ⟨dom1, expr1⟩, hstep, rfl⟩ := hp
      obtain ⟨_, hdom1⟩ := Cell.holds_append.mp hdom
      have hdom1' : Cell.holds A (pushMany (fun i => (valsRest i).eval A ρ) ρ) dom1 :=
        (Cell.substMany_holds A ρ valsRest dom1).mp hdom1
      have hsat := pieces1_sound A (pushMany (fun i => (valsRest i).eval A ρ) ρ) cell
        (dom1, expr1) hstep hdom1'
      have heval : (expr1.substMany valsRest).eval A ρ =
          expr1.eval A (pushMany (fun i => (valsRest i).eval A ρ) ρ) :=
        Affine.eval_substMany A ρ valsRest expr1
      change Cell.holds A (push ((expr1.substMany valsRest).eval A ρ)
        (pushMany (fun i => (valsRest i).eval A ρ) ρ)) cell
      rwa [heval]

theorem selectCell_complete (A : Axis) (ρ : Nat → A.V) :
    ∀ (d : Nat) (cell : Cell),
      (∃ ks : Fin d → A.V, Cell.holds A (pushMany ks ρ) cell) →
      ∃ p ∈ selectCell d cell, Cell.holds A ρ p.1
  | 0, cell, ⟨_, h⟩ => ⟨(cell, Fin.elim0), List.mem_singleton.mpr rfl, h⟩
  | d + 1, cell, ⟨ks, h⟩ => by
      have hproj : Cell.holds A (pushMany (fun i => ks i.succ) ρ) (project1 cell) :=
        (project1_iff A (pushMany (fun i => ks i.succ) ρ) cell).mp ⟨ks 0, h⟩
      obtain ⟨⟨domRest, valsRest⟩, hrest, hdomRest⟩ :=
        selectCell_complete A ρ d (project1 cell) ⟨fun i => ks i.succ, hproj⟩
      have hprojRest : Cell.holds A (pushMany (fun i => (valsRest i).eval A ρ) ρ) (project1 cell) :=
        selectCell_sound A ρ d (project1 cell) (domRest, valsRest) hrest hdomRest
      obtain ⟨⟨dom1, expr1⟩, hstep, hdom1⟩ :=
        pieces1_complete A (pushMany (fun i => (valsRest i).eval A ρ) ρ) cell hprojRest
      refine ⟨(domRest ++ dom1.substMany valsRest,
        finCons (expr1.substMany valsRest) valsRest), ?_, ?_⟩
      · exact List.mem_flatMap.mpr ⟨(domRest, valsRest), hrest,
          List.mem_map.mpr ⟨(dom1, expr1), hstep, rfl⟩⟩
      · exact Cell.holds_append.mpr ⟨hdomRest, (Cell.substMany_holds A ρ valsRest dom1).mpr hdom1⟩

theorem selectCell_disjoint (A : Axis) (ρ : Nat → A.V) :
    ∀ (d : Nat) (cell : Cell), PairwiseDisjoint A ρ (selectCell d cell)
  | 0, _ => by simp [PairwiseDisjoint, selectCell]
  | d + 1, cell => by
      unfold PairwiseDisjoint selectCell
      rw [List.pairwise_flatMap]
      constructor
      · intro r _
        rw [List.pairwise_map]
        refine (pieces1_disjoint A (pushMany (fun i => (r.2 i).eval A ρ) ρ) cell).imp ?_
        intro p₁ p₂ hdisj ⟨h₁, h₂⟩
        exact hdisj ⟨(Cell.substMany_holds A ρ r.2 p₁.1).mp (Cell.holds_append.mp h₁).2,
          (Cell.substMany_holds A ρ r.2 p₂.1).mp (Cell.holds_append.mp h₂).2⟩
      · refine (selectCell_disjoint A ρ d (project1 cell)).imp ?_
        intro r₁ r₂ hdisj p₁ hp₁ p₂ hp₂ ⟨h₁, h₂⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₁
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp₂
        exact hdisj ⟨(Cell.holds_append.mp h₁).1, (Cell.holds_append.mp h₂).1⟩

theorem projectMany_iff (A : Axis) (ρ : Nat → A.V) :
    ∀ (d : Nat) (cell : Cell),
      (∃ ks : Fin d → A.V, Cell.holds A (pushMany ks ρ) cell) ↔
      Cell.holds A ρ (projectMany d cell)
  | 0, cell => ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
  | d + 1, cell => by
      constructor
      · rintro ⟨ks, h⟩
        have h1 := (project1_iff A (pushMany (fun i => ks i.succ) ρ) cell).mp ⟨ks 0, h⟩
        exact (projectMany_iff A ρ d (project1 cell)).mp ⟨fun i => ks i.succ, h1⟩
      · intro h
        obtain ⟨ks', h'⟩ := (projectMany_iff A ρ d (project1 cell)).mpr h
        obtain ⟨k0, h0⟩ := (project1_iff A (pushMany ks' ρ) cell).mpr h'
        exact ⟨finCons k0 ks', h0⟩

/-- Piecewise rational-affine selector for a supplied rational-linear DNF relation `D(k, x)`. -/
def selectDNF (d : Nat) (dnf : DNF) : List (Piece d) :=
  dnf.flatMap (selectCell d)

theorem selectDNF_sound (A : Axis) (ρ : Nat → A.V) (d : Nat) (dnf : DNF) :
    ∀ p ∈ selectDNF d dnf, Cell.holds A ρ p.1 →
      DNF.holds A (pushMany (fun i => (p.2 i).eval A ρ) ρ) dnf := by
  intro p hp hdom
  obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.mp hp
  exact ⟨c, hc, selectCell_sound A ρ d c p hpc hdom⟩

theorem selectDNF_complete (A : Axis) (ρ : Nat → A.V) (d : Nat) (dnf : DNF)
    (h : ∃ ks : Fin d → A.V, DNF.holds A (pushMany ks ρ) dnf) :
    ∃ p ∈ selectDNF d dnf, Cell.holds A ρ p.1 := by
  obtain ⟨ks, c, hc, hsat⟩ := h
  obtain ⟨p, hpc, hdom⟩ := selectCell_complete A ρ d c ⟨ks, hsat⟩
  exact ⟨p, List.mem_flatMap.mpr ⟨c, hc, hpc⟩, hdom⟩

/-- Deterministic single-valued partial evaluation of a piece list, choosing the first
    piece whose guard holds at `ρ`. -/
noncomputable def evalPieces (A : Axis) {d : Nat} : List (Piece d) → (Nat → A.V) → Option (Fin d → A.V)
  | [], _ => none
  | (dom, vals) :: rest, ρ =>
      open Classical in
      if Cell.holds A ρ dom then some (fun i => (vals i).eval A ρ)
      else evalPieces A rest ρ

theorem evalPieces_mem_of_some {A : Axis} {d : Nat} {ps : List (Piece d)} {ρ : Nat → A.V}
    {ks : Fin d → A.V} (h : evalPieces A ps ρ = some ks) :
    ∃ p ∈ ps, Cell.holds A ρ p.1 ∧ ks = (fun i => (p.2 i).eval A ρ) := by
  induction ps with
  | nil => simp [evalPieces] at h
  | cons p rest ih =>
    rcases p with ⟨dom, vals⟩
    unfold evalPieces at h
    split at h
    · rename_i hdom
      injection h with eq
      exact ⟨(dom, vals), List.mem_cons_self, hdom, eq.symm⟩
    · obtain ⟨q, hq, hdom, heq⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hdom, heq⟩

theorem evalPieces_some_of_mem {A : Axis} {d : Nat} {ps : List (Piece d)} {ρ : Nat → A.V}
    (h : ∃ p ∈ ps, Cell.holds A ρ p.1) : ∃ ks, evalPieces A ps ρ = some ks := by
  induction ps with
  | nil => obtain ⟨_, hm, _⟩ := h; cases hm
  | cons p rest ih =>
    rcases p with ⟨dom, vals⟩
    unfold evalPieces
    split
    · exact ⟨_, rfl⟩
    · rename_i hnot
      obtain ⟨q, hq, hdom⟩ := h
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact (hnot hdom).elim
      · exact ih ⟨q, hrest, hdom⟩

/-- Soundness of the single-valued partial selector on any supplied rational-linear DNF. -/
theorem selectDNF_eval_sound (A : Axis) (ρ : Nat → A.V) (d : Nat) (dnf : DNF)
    {ks : Fin d → A.V} (h : evalPieces A (selectDNF d dnf) ρ = some ks) :
    DNF.holds A (pushMany ks ρ) dnf := by
  obtain ⟨p, hp, hdom, rfl⟩ := evalPieces_mem_of_some h
  exact selectDNF_sound A ρ d dnf p hp hdom

/-- Exact projection domain: `evalPieces (selectDNF d dnf)` returns `some` iff a witness exists. -/
theorem selectDNF_eval_some_iff (A : Axis) (ρ : Nat → A.V) (d : Nat) (dnf : DNF) :
    (∃ ks, evalPieces A (selectDNF d dnf) ρ = some ks) ↔
    ∃ ks : Fin d → A.V, DNF.holds A (pushMany ks ρ) dnf := by
  constructor
  · rintro ⟨ks, h⟩; exact ⟨ks, selectDNF_eval_sound A ρ d dnf h⟩
  · intro h; exact evalPieces_some_of_mem (selectDNF_complete A ρ d dnf h)

/-- Evaluating any piece list at embedded rational inputs picks the same piece and
    returns the embedded rational output tuple. -/
theorem evalPieces_embed (A : Axis) {d : Nat} (ps : List (Piece d)) (ρ : Nat → A.Q.V) :
    evalPieces A ps (A.embed ∘ ρ) =
      (evalPieces A.Q ps ρ).map (fun ks i => A.embed (ks i)) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨dom, vals⟩
    unfold evalPieces
    by_cases hq : Cell.holds A.Q ρ dom
    · have ha : Cell.holds A (A.embed ∘ ρ) dom := (Cell.holds_embed A ρ dom).mpr hq
      simp only [ha, hq, ↓reduceIte, Option.map_some]
      congr 1
      funext i
      exact Affine.eval_embed A ρ (vals i)
    · have ha : ¬ Cell.holds A (A.embed ∘ ρ) dom := fun h => hq ((Cell.holds_embed A ρ dom).mp h)
      simp only [ha, hq, ↓reduceIte]
      exact ih

/-! ### Open rational boxes and open-box admission selection -/

/-- A rational open interval `(loNum / loDen, hiNum / hiDen)` with positive integer denominators. -/
structure RationalInterval where
  loNum : Int
  loDen : Int
  loDen_pos : 0 < loDen
  hiNum : Int
  hiDen : Int
  hiDen_pos : 0 < hiDen
deriving Repr

/-- A `d`-dimensional rational open box `∏_{i < d} (a_i, b_i)`. -/
abbrev RationalBox (d : Nat) := Fin d → RationalInterval

def RationalBox.mem (A : Axis) {d : Nat} (W : RationalBox d) (ks : Fin d → A.V) : Prop :=
  ∀ i : Fin d,
    ¬ A.le (ks i) (A.divide (W i).loDen (A.cast (W i).loNum)) ∧
    ¬ A.le (A.divide (W i).hiDen (A.cast (W i).hiNum)) (ks i)

/-- The `2d` strict rational-linear inequalities describing `ks ∈ W` at slots `0 .. d - 1`. -/
def RationalBox.atoms {d : Nat} (W : RationalBox d) : Cell :=
  (List.finRange d).flatMap fun i =>
    [⟨.scale (-(W i).loDen) (.var i.val), -(W i).loNum, true⟩,
     ⟨.scale (W i).hiDen (.var i.val), (W i).hiNum, true⟩]

theorem RationalBox.atoms_holds (A : Axis) {d : Nat} (W : RationalBox d)
    (ks : Fin d → A.V) (ρ : Nat → A.V) :
    Cell.holds A (pushMany ks ρ) W.atoms ↔ W.mem A ks := by
  constructor
  · intro h i
    have hlo := h ⟨.scale (-(W i).loDen) (.var i.val), -(W i).loNum, true⟩
      (List.mem_flatMap.mpr ⟨i, mem_finRange i, by simp⟩)
    have hhi := h ⟨.scale (W i).hiDen (.var i.val), (W i).hiNum, true⟩
      (List.mem_flatMap.mpr ⟨i, mem_finRange i, by simp⟩)
    simp only [Atom.holds, ↓reduceIte, Linear.eval, pushMany_lt ks ρ i.isLt] at hlo hhi
    constructor
    · intro bad
      apply hlo
      have hs := (A.scale (W i).loDen_pos _ _).mpr bad
      rw [A.divisible (W i).loDen_pos] at hs
      rw [← A.neg_cast, ← A.neg_mul, A.reverse]
      exact hs
    · intro bad
      apply hhi
      have hs := (A.scale (W i).hiDen_pos _ _).mpr bad
      rw [A.divisible (W i).hiDen_pos] at hs
      exact hs
  · intro h atom hatom
    obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp hatom
    have ⟨hlo, hhi⟩ := h i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · simp only [Atom.holds, ↓reduceIte, Linear.eval, pushMany_lt ks ρ i.isLt]
      intro bad
      rw [← A.neg_cast, ← A.neg_mul, A.reverse] at bad
      apply hlo
      rw [← A.scale (W i).loDen_pos, A.divisible (W i).loDen_pos]
      exact bad
    · simp only [Atom.holds, ↓reduceIte, Linear.eval, pushMany_lt ks ρ i.isLt]
      intro bad
      apply hhi
      rw [← A.scale (W i).hiDen_pos, A.divisible (W i).hiDen_pos]
      exact bad

/-- Intersect a DNF admission relation `A(k, x)` with a rational open box `W` on `k`. -/
def intersectBox {d : Nat} (adm : DNF) (W : RationalBox d) : DNF :=
  adm.map (fun c => c ++ W.atoms)

theorem intersectBox_holds (A : Axis) {d : Nat} (adm : DNF) (W : RationalBox d)
    (ks : Fin d → A.V) (ρ : Nat → A.V) :
    DNF.holds A (pushMany ks ρ) (intersectBox adm W) ↔
    DNF.holds A (pushMany ks ρ) adm ∧ W.mem A ks := by
  constructor
  · rintro ⟨c', hc', hsat⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨ha, hw⟩ := Cell.holds_append.mp hsat
    exact ⟨⟨c, hc, ha⟩, (W.atoms_holds A ks ρ).mp hw⟩
  · rintro ⟨⟨c, hc, ha⟩, hw⟩
    exact ⟨c ++ W.atoms, List.mem_map.mpr ⟨c, hc, rfl⟩,
      Cell.holds_append.mpr ⟨ha, (W.atoms_holds A ks ρ).mpr hw⟩⟩

/-- Piecewise rational-affine selector for `A_x ∩ W` over any rational open box `W`. -/
def selectOpenBox (d : Nat) (adm : DNF) (W : RationalBox d) : List (Piece d) :=
  selectDNF d (intersectBox adm W)

theorem selectOpenBox_sound (A : Axis) (ρ : Nat → A.V) (d : Nat) (adm : DNF) (W : RationalBox d)
    {ks : Fin d → A.V} (h : evalPieces A (selectOpenBox d adm W) ρ = some ks) :
    DNF.holds A (pushMany ks ρ) adm ∧ W.mem A ks :=
  (intersectBox_holds A adm W ks ρ).mp (selectDNF_eval_sound A ρ d (intersectBox adm W) h)

theorem selectOpenBox_some_iff (A : Axis) (ρ : Nat → A.V) (d : Nat) (adm : DNF) (W : RationalBox d) :
    (∃ ks, evalPieces A (selectOpenBox d adm W) ρ = some ks) ↔
    ∃ ks : Fin d → A.V, DNF.holds A (pushMany ks ρ) adm ∧ W.mem A ks := by
  rw [selectOpenBox, selectDNF_eval_some_iff]
  exact exists_congr fun ks => intersectBox_holds A adm W ks ρ

theorem selectOpenBox_rational (A : Axis) (ρ : Nat → A.Q.V) (d : Nat) (adm : DNF)
    (W : RationalBox d) :
    evalPieces A (selectOpenBox d adm W) (A.embed ∘ ρ) =
      (evalPieces A.Q (selectOpenBox d adm W) ρ).map (fun ks i => A.embed (ks i)) :=
  evalPieces_embed A (selectOpenBox d adm W) ρ

end InvarGenT.Uniform
