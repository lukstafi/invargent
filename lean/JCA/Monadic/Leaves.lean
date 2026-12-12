import JCA.Monadic.Names
import JCA.Decision.Enumerate

namespace JCA.Monadic
open Words Pattern

variable {S : Type} {rank : S → Nat} {n : Nat}

abbrev Tips (rank : S → Nat) (n : Nat) := Fin n → Leaf (Const rank) (Fin n)

def names (n : Nat) := List.ofFn (fun i : Fin n => i)
@[simp] theorem named (i : Fin n) : i ∈ names n := List.mem_ofFn.mpr ⟨i,rfl⟩

def leaves (rank : S → Nat) (symbols : List S) (n : Nat) :
    List (Leaf (Const rank) (Fin n)) :=
  (symbols.filterMap fun s => if h : rank s = 0 then some (.inl ⟨s,h⟩) else none)
    ++ (names n).map Sum.inr

theorem listed {symbols : List S} (cover : ∀ s, s ∈ symbols) (l : Leaf (Const rank) (Fin n)) :
    l ∈ leaves rank symbols n := by
  cases l with
  | inl z =>
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨z.val,cover _,by rw [dif_pos z.property]⟩
  | inr i => exact List.mem_append_right _ (List.mem_map.mpr ⟨i,named i,rfl⟩)

variable (U : Fin n → Prop) [DecidablePred U] (tips : Tips rank n)
    (σ : Fin n → List (Letter rank))

def admissible :=
  (names n).all fun i => if U i then
    match tips i with
    | .inl _ => false
    | .inr p => (names n).all fun j => if j < i then
      match tips j with
      | .inl _ => true
      | .inr q => p != q
      else true
    else true

theorem test_iff :
    admissible U tips ↔ Fresh U (tuple U tips σ) := by
  have occurs_iff (i p) : occurs p (tuple U tips σ i) ↔ tips i = .inr p :=
    in_rebuild ..
  have bare (i) (h : U i) (p) :
      tuple U tips σ i = hole p ↔ tips i = .inr p := by
    simp only [tuple,rebuild,chosen,if_pos h,spell]
    cases tips i <;> simp
  constructor
  · intro ok i hi
    have cur := List.all_eq_true.mp ok i (named i)
    rw [if_pos hi] at cur
    cases e : tips i with
    | inl => rw [e] at cur; contradiction
    | inr p =>
      rw [e] at cur
      refine ⟨p,(bare i hi p).mpr e,?_⟩
      intro j lt occ
      have seen := List.all_eq_true.mp cur j (named j)
      simp [lt,(occurs_iff _ _).mp occ] at seen
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    split
    · rename_i hi
      obtain ⟨p,eq,left⟩ := h i hi
      rw [(bare i hi p).mp eq]
      apply List.all_eq_true.mpr
      intro j _
      split
      · rename_i lt
        have diff := mt (occurs_iff j p).mpr (left j lt)
        cases e : tips j <;> simp_all [ne_comm]
      · rfl
    · rfl

theorem as_tuple (mono : Mono rank) {P : Fin n → Pattern rank (Fin n)} (fresh : Fresh U P) :
    ∃ tips : Tips rank n, ∃ σ, admissible U tips ∧ P = tuple U tips σ := by
  let t i := flatten mono (P i)
  let tips i := (t i).leaf
  let σ i := (t i).word
  have same : P = tuple U tips σ := by
    funext i
    unfold tuple chosen
    split
    · rename_i u
      obtain ⟨p,eq,_⟩ := fresh i u
      simp [tips,t,eq,flatten,rebuild,spell]
    · exact (tree_roundtrip mono _).symm
  exact ⟨tips,σ,(test_iff U tips σ).mpr (same ▸ fresh),same⟩

end JCA.Monadic
