import JCA.Decoder

/- Extend all-modes agreement from equality to a directed relation.
   A parse sees matching lists of children related at every requested mode. -/
namespace JCA.Repeated
open Binary BinaryJCA.OneConstant

variable {S A : Type} {L : Layout S} {M : Algebra S A}

def Aligned (R : A → A → Prop) (l r : Option (List (Nat → A))) :=
  (l = none ∧ r = none) ∨
  ∃ (X : Type) (xs : List X) (f g : X → Nat → A),
    l = some (xs.map f) ∧ r = some (xs.map g) ∧ ∀ x ∈ xs, ∀ k, R (f x k) (g x k)

structure Monotone (M : Algebra S A) (R : A → A → Prop) : Prop where
  refl : ∀ a, R a a
  op : ∀ {X : Type} s (xs : List X) (f g : X → A), (∀ x ∈ xs, R (f x) (g x)) →
    R (M.op s (xs.map f)) (M.op s (xs.map g))

namespace Monotone
variable {R : A → A → Prop} (h : Monotone M R)
    {l r : Observations A} (matchAt : ∀ i n, Aligned R (l i n) (r i n))

include h matchAt in
theorem scan_rel (L : Layout S) (k : Nat) (gs : List S) : R (scan L M l k gs) (scan L M r k gs) := by
  induction gs with
  | nil => exact h.refl _
  | cons s gs ih =>
    rcases matchAt (L.tag s) (L.arity s) with ⟨a,b⟩ | ⟨X,xs,f,g,a,b,reach⟩
    · simpa only [scan,a,b] using ih
    · rw [scan,scan,a,b]
      simp only [List.map_map,Function.comp_def]
      exact h.op s xs _ _ fun x hx => reach x hx 0

include h matchAt in
theorem action_rel (L : Layout S) (k : Nat) : R (action L M k l) (action L M k r) := by
  unfold action
  split
  · rcases matchAt k 1 with ⟨a,b⟩ | ⟨X,xs,f,g,a,b,reach⟩
    · rw [a,b]; exact h.refl _
    · rw [a,b]
      match xs with
      | [] => exact h.refl _
      | [x] => exact reach x (.head _) (k+1)
      | _::_::_ => exact h.refl _
  · exact h.scan_rel matchAt L k _

include h in
theorem context (L : Layout S) {X Y : Type} (left right : X → BinaryJCA.Tree Y)
    (hl : ∀ x, state L.bound (left x) = .opaque)
    (hr : ∀ x, state L.bound (right x) = .opaque)
    (ports : ∀ x k, R (decode L M (left x) k) (decode L M (right x) k))
    (body : BinaryJCA.Tree X) (k : Nat) :
    R (decode L M (body.sub left) k) (decode L M (body.sub right) k) := by
  induction body, k using BinaryMarker.interpret.induct L.bound with
  | case1 t k ih =>
    by_cases hole : ∃ x, t = .hole x
    · obtain ⟨x,rfl⟩ := hole
      exact ports x k
    have root : ∀ x, t ≠ .hole x := by simpa using hole
    rw [decode_step,decode_step]
    apply h.action_rel
    intro i n
    simp only [see,parse_sub _ _ hl _ _ _ root,parse_sub _ _ hr _ _ _ root]
    cases eq : parse L.bound i n t with
    | none => exact .inl ⟨rfl,rfl⟩
    | some xs =>
      simp only [Option.map,List.map_map]
      exact .inr ⟨_,xs,_,_,rfl,rfl,fun x mem m => ih i n xs eq ⟨x,mem⟩ m⟩

end Monotone
end JCA.Repeated
