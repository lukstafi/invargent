import InvarGenT.Shared.Returns
import InvarGenT.Rational.Subsort

namespace InvarGenT.Runtime.Shared
open InvarGenT.Rational AllRecursiveTypings

/-- Choose one numerator and positive denominator representing a rational
    coordinate in `A.Q.V`. This mathematical encoding establishes type
    identity without adding a rational runtime node to the core heap. -/
noncomputable def rep (A : Axis) (q : A.Q.V) : Int × Int :=
  let h := A.represented q
  (h.choose, h.choose_spec.choose)

theorem rep_spec (A : Axis) (q : A.Q.V) :
    0 < (rep A q).2 ∧ A.embed q = A.divide (rep A q).2 (A.cast (rep A q).1) :=
  (A.represented q).choose_spec.choose_spec

theorem rep_injective (A : Axis) {x y : A.Q.V} (eq : rep A x = rep A y) : x = y := by
  apply A.embed_injective.mp
  rw [(rep_spec A x).2, (rep_spec A y).2, eq]

/-- Mixed public key tuples with `p` integer coordinates and `q` rational
    coordinates over any `Axis`. -/
abbrev MixedKey (A : Axis) (p q : Nat) := (Fin p → Int) × (Fin q → A.Q.V)

namespace MixedKey

private theorem ofFn_injective {α : Type} {n : Nat} {f g : Fin n → α}
    (eq : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have h := congrArg (fun xs => xs[i.val]?) eq
  simpa [List.getElem?_ofFn, i.isLt] using h

private theorem flatten_pairs_injective {α : Type} {n : Nat} {f g : Fin n → α × α}
    (eq : (List.ofFn fun i => [(f i).1, (f i).2]).flatten =
          (List.ofFn fun i => [(g i).1, (g i).2]).flatten) : f = g := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.cons.injEq] at eq
    obtain ⟨h1, h2, rest⟩ := eq
    have tail := ih rest
    funext i
    refine Fin.cases ?_ ?_ i
    · exact Prod.ext h1 h2
    · intro j
      exact congrFun tail j

noncomputable def code (A : Axis) {p q : Nat} (k : MixedKey A p q) : List Int :=
  List.ofFn k.1 ++ (List.ofFn fun j => [(rep A (k.2 j)).1, (rep A (k.2 j)).2]).flatten

theorem code_injective (A : Axis) {p q : Nat} {k j : MixedKey A p q}
    (eq : code A k = code A j) : k = j := by
  unfold code at eq
  have len : (List.ofFn k.1).length = (List.ofFn j.1).length := by simp
  obtain ⟨hi, hq⟩ := List.append_inj eq len
  have h1 : k.1 = j.1 := ofFn_injective hi
  have hp : (fun m => rep A (k.2 m)) = (fun m => rep A (j.2 m)) := flatten_pairs_injective hq
  have h2 : k.2 = j.2 := funext fun m => rep_injective A (congrFun hp m)
  exact Prod.ext h1 h2

end MixedKey

/-- Package family with `p` integer public coordinates, `q` rational public
    coordinates, an observed `Integer` payload, and arbitrary private witnesses
    `W` (which may include integer, rational or other witnesses). -/
noncomputable def mixedFamily (A : Axis) (p q : Nat) (W : Type) (tag : Nat)
    (post : MixedKey A p q → Int → W → Prop) : Family (MixedKey A p q) W where
  tag := tag
  code := MixedKey.code A
  injective := MixedKey.code_injective A
  post := post

section ScaledOddWidth

variable (A : Axis)

/-- Written domain of `examples/scaled_result_key.gadt`:
    `0 ≤ i ≤ 1`, `2 ≤ n`, `0 ≤ x`, `2 x ≤ n`, `min(x, 1 - i) ≤ 0`. -/
def scaledDomain (i n : Int) (x : A.Q.V) : Prop :=
  0 ≤ i ∧ i ≤ 1 ∧ 2 ≤ n ∧
  A.Q.le (A.Q.cast 0) x ∧
  A.Q.le (A.Q.mul 2 x) (A.Q.cast n) ∧
  (A.Q.le x (A.Q.cast 0) ∨ 1 ≤ i)

/-- Written package of `examples/scaled_result_key.gadt` for payload `r : Int`. -/
def scaledPost (i n : Int) (x : A.Q.V) (r : Int) : Prop :=
  0 ≤ r ∧ r ≤ i ∧
  (A.Q.le (A.Q.add (A.Q.mul 2 x) (A.Q.cast r)) (A.Q.cast n) ∨
   A.Q.le (A.Q.cast (n + 2)) (A.Q.add (A.Q.mul 2 x) (A.Q.cast r)))

noncomputable def scaledFamily (tag : Nat) : Family (MixedKey A 2 1) Unit :=
  mixedFamily A 2 1 Unit tag fun k r _ => scaledPost A (k.1 0) (k.1 1) (k.2 0) r

/-- At odd width `n = 5` and flag `i = 1`, the rational key `5/2` is admitted
    and excludes `r = 1`, while every integral key `k : Int` in `[0, 5/2]`
    still permits `r = 1`. Thus `Common` over rational keys forces `r = 0`,
    and restricting to integral keys leaves `r = 1` possible. -/
theorem scaled_odd_width (tag : Nat) :
    let xHalf : A.Q.V := A.Q.divide 2 (A.Q.cast 5)
    let allowed : MixedKey A 2 1 → Prop := fun k =>
      k.1 0 = 1 ∧ k.1 1 = 5 ∧ scaledDomain A 1 5 (k.2 0)
    scaledDomain A 1 5 xHalf ∧
    ¬ scaledPost A 1 5 xHalf 1 ∧
    (∀ k : Int, scaledDomain A 1 5 (A.Q.cast k) → scaledPost A 1 5 (A.Q.cast k) 1) ∧
    (∀ r : Int, Common allowed (scaledFamily A tag).post r → r = 0) := by
  intro xHalf allowed
  let keyHalf : MixedKey A 2 1 := (fun j => if j.val = 0 then 1 else 5, fun _ => xHalf)
  have two_pos : (0 : Int) < 2 := by decide
  have twice_half : A.Q.mul 2 xHalf = A.Q.cast 5 := A.Q.divisible two_pos (A.Q.cast 5)
  have hk := AllRecursiveTypings.half_key (n := 5) (f := 1) (r := 1) (by omega) (by omega) (by omega)
  have nonneg_half : A.Q.le (A.Q.cast 0) xHalf := by
    rw [← A.Q.scale two_pos, A.Q.mul_cast, twice_half, A.Q.cast_le]
    omega
  have dom_half : scaledDomain A 1 5 xHalf := by
    refine ⟨by omega, by omega, by omega, nonneg_half, ?_, Or.inr (by omega)⟩
    rw [twice_half, A.Q.cast_le]
    omega
  have excl_half : ¬ scaledPost A 1 5 xHalf 1 := by
    rintro ⟨_, _, left | right⟩
    · rw [twice_half, A.Q.cast_add, A.Q.cast_le] at left
      exact hk.2 (Or.inl left)
    · rw [twice_half, A.Q.cast_add, A.Q.cast_le] at right
      exact hk.2 (Or.inr right)
  refine ⟨dom_half, excl_half, ?_, ?_⟩
  · intro k hdom
    refine ⟨by omega, by omega, ?_⟩
    rw [A.Q.mul_cast, A.Q.cast_add, A.Q.cast_le, A.Q.cast_le]
    by_cases h : 2 * k ≤ 4
    · exact Or.inl (by omega)
    · have no := AllRecursiveTypings.odd_width 2 k
      have hi : 2 * k ≤ 5 := by
        have := hdom.2.2.2.2.1
        rw [A.Q.mul_cast, A.Q.cast_le] at this
        exact this
      omega
  · intro r hcommon
    obtain ⟨_, hpost⟩ := hcommon keyHalf ⟨rfl, rfl, dom_half⟩
    change scaledPost A 1 5 xHalf r at hpost
    have lo : 0 ≤ r := hpost.1
    have hi : r ≤ 1 := hpost.2.1
    by_cases hr : r = 0
    · exact hr
    · have eq1 : r = 1 := by omega
      subst eq1
      exact (excl_half hpost).elim

end ScaledOddWidth
end InvarGenT.Runtime.Shared
