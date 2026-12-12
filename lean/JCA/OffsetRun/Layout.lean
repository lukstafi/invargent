import JCA.Offsets.Reduction
import JCA.Direct.Polynomial

namespace JCA.OffsetRun
open Offsets

variable {S X Y I H A : Type} {rank : S → Nat} {n : Nat}

/-- The first three blocks contain z, h and y. Marker and copy use
    two further blocks of the same rectangular size. -/
def width (n : Nat) := 3*n + 2*span n

theorem below (i : Fin n) (j : Port n) : index i j < span n := by
  have := Nat.mul_le_mul_right (count n) i.isLt
  rw [Nat.succ_mul] at this
  unfold index span
  omega

def slot : Wire n → Fin (width n)
  | .z i => ⟨i.val,by unfold width; omega⟩
  | .h i => ⟨n+i.val,by unfold width; omega⟩
  | .y i => ⟨2*n+i.val,by unfold width; omega⟩
  | .marker i j => ⟨3*n+index i j,by have := below i j; unfold width; omega⟩
  | .copy i j => ⟨3*n+span n+index i j,by have := below i j; unfold width; omega⟩

theorem unique {x y : Wire n} (eq : slot x = slot y) : x = y := by
  have h := congrArg Fin.val eq
  cases x <;> cases y <;> simp only [slot] at h
  all_goals try omega
  all_goals try (congr 1; apply Fin.ext; omega)
  all_goals
    rename_i i j r u
    have left := below i j
    have right := below r u
    first
    | omega
    | obtain ⟨rfl,rfl⟩ := separate (show index i j = index r u by omega)
      rfl

def place (f : X → Y) (es : Constraint rank X) :=
  es.map (Eqn.map fun x => .hole (f x))

theorem on_pattern (f : X → Y) (D C : I → Constraint rank X) (P : Y → Pattern rank H) :
    Answers (place f ∘ D) (place f ∘ C) (inst P) ↔ Answers D C (inst (P ∘ f)) := by
  simp only [Answers,Function.comp_apply,place,holds_map,Pattern.eval]
  constructor
  · intro h i
    obtain ⟨⟨v,⟨θ,eq⟩,ok⟩,all⟩ := h i
    refine ⟨⟨v ∘ f,⟨θ,fun x => eq _⟩,ok⟩,?_⟩
    rintro _ ⟨ρ,e⟩
    rw [funext e]
    exact all _ ⟨ρ,fun _ => rfl⟩
  · intro h i
    obtain ⟨⟨v,⟨θ,eq⟩,ok⟩,all⟩ := h i
    rw [funext eq] at ok
    refine ⟨⟨_,⟨θ,fun _ => rfl⟩,ok⟩,?_⟩
    rintro v ⟨ρ,e⟩
    exact all (v ∘ f) ⟨ρ,fun x => e _⟩

/-- Injective coordinate changes preserve plain answers. Coordinates
    outside the image can take a fixed ground value. -/
theorem renumber (a : Tree rank) (f : X → Y) (inj : ∀ {x y}, f x = f y → x = y)
    (i : I) {xs : List X} (cx : ∀ x, x ∈ xs) {ys : List Y} (cy : ∀ y, y ∈ ys)
    (D C : I → Constraint rank X) :
    HasAnswer (place f ∘ D) (place f ∘ C) ↔ HasAnswer D C := by
  classical
  rw [answers_are_patterns i cy,answers_are_patterns i cx]
  constructor
  · rintro ⟨H,P,h⟩
    exact ⟨_,_,(on_pattern f D C P).mp h⟩
  · rintro ⟨H,P,h⟩
    let Q (y : Y) := if m : ∃ x, f x = y then P m.choose else Pattern.lift a
    have back : Q ∘ f = P := by
      funext x
      have m : ∃ z, f z = f x := ⟨_,rfl⟩
      simp only [Function.comp_apply,Q,dif_pos m,inj m.choose_spec]
    exact ⟨H,Q,(on_pattern f D C Q).mpr (by rwa [back])⟩

end JCA.OffsetRun
